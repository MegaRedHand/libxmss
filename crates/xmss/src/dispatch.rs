//! The engine on the fastest kernel of this CPU.
#![allow(unsafe_code)]

use crate::hash::{Hash, Seed};
#[cfg(target_arch = "aarch64")]
use crate::kernels::neon;
#[cfg(target_arch = "x86_64")]
use crate::kernels::{avx2, avx512};
use crate::lanes;
pub use crate::lanes::{Claim, Counter, Tree, digest_block, hash_of, level_start};
use crate::vrf_lanes::{self, Value};
use crate::wots::{Digits, VALUES_LEN};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Scalar,
    #[cfg(target_arch = "aarch64")]
    Neon,
    #[cfg(target_arch = "x86_64")]
    Avx2,
    #[cfg(target_arch = "x86_64")]
    Avx512,
}

/// A kernel that this CPU has. The results never depend on it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Engine(Kind);

#[cfg(target_arch = "x86_64")]
fn avx2() -> bool {
    std::arch::is_x86_feature_detected!("avx2")
        && std::arch::is_x86_feature_detected!("bmi1")
        && std::arch::is_x86_feature_detected!("bmi2")
}

impl Engine {
    /// The kernel that every CPU has.
    pub const SCALAR: Engine = Engine(Kind::Scalar);

    /// Every kernel of this CPU, to compare them.
    pub fn available() -> Vec<Engine> {
        let mut out = vec![Engine::SCALAR];
        #[cfg(target_arch = "aarch64")]
        if std::arch::is_aarch64_feature_detected!("sha3") {
            out.push(Engine(Kind::Neon));
        }
        #[cfg(target_arch = "x86_64")]
        if avx2() {
            out.push(Engine(Kind::Avx2));
        }
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("avx512f") {
            out.push(Engine(Kind::Avx512));
        }
        out
    }

    /// The fastest kernel of this CPU.
    pub fn detect() -> Engine {
        #[cfg(target_arch = "aarch64")]
        if std::arch::is_aarch64_feature_detected!("sha3") {
            return Engine(Kind::Neon);
        }
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("avx512f") {
            return Engine(Kind::Avx512);
        }
        #[cfg(target_arch = "x86_64")]
        if avx2() {
            return Engine(Kind::Avx2);
        }
        Engine::SCALAR
    }

    /// The signatures verified together by [`Engine::verify`], at most.
    pub fn width(self) -> usize {
        match self.0 {
            Kind::Scalar => 1,
            #[cfg(target_arch = "aarch64")]
            Kind::Neon => 2,
            #[cfg(target_arch = "x86_64")]
            Kind::Avx2 => 4,
            #[cfg(target_arch = "x86_64")]
            Kind::Avx512 => 8,
        }
    }

    // SAFETY of the calls below: only `detect` and `available` make the kinds other than `Scalar`, on a CPU that has
    // their instructions.

    /// [`lanes::subtree`]
    pub fn subtree(self, p: &Hash, seed: &Seed, first: u32, height: u32, tree: &mut Tree) {
        match self.0 {
            Kind::Scalar => lanes::subtree::<u64>(p, seed, first, height, tree),
            #[cfg(target_arch = "aarch64")]
            Kind::Neon => unsafe { neon::subtree(p, seed, first, height, tree) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx2 => unsafe { avx2::subtree(p, seed, first, height, tree) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx512 => unsafe { avx512::subtree(p, seed, first, height, tree) },
        }
    }

    /// [`lanes::search`]
    pub fn search(self, block: &[u64; 17], r: Counter, from: u64, to: u64) -> u64 {
        match self.0 {
            Kind::Scalar => lanes::search::<u64>(block, r, from, to),
            #[cfg(target_arch = "aarch64")]
            Kind::Neon => unsafe { neon::search(block, r, from, to) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx2 => unsafe { avx2::search(block, r, from, to) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx512 => unsafe { avx512::search(block, r, from, to) },
        }
    }

    /// [`lanes::open`]
    pub fn open(self, p: &Hash, seed: &Seed, e: u32, x: &Digits) -> [u8; VALUES_LEN] {
        match self.0 {
            Kind::Scalar => lanes::open::<u64>(p, seed, e, x),
            #[cfg(target_arch = "aarch64")]
            Kind::Neon => unsafe { neon::open(p, seed, e, x) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx2 => unsafe { avx2::open(p, seed, e, x) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx512 => unsafe { avx512::open(p, seed, e, x) },
        }
    }

    /// [`lanes::verify`], of `1..=self.width()` claims. Any other number of them is refused.
    pub fn verify(self, claims: &[Claim]) -> [bool; 8] {
        if claims.is_empty() || claims.len() > self.width() {
            return [false; 8];
        }
        match self.0 {
            Kind::Scalar => lanes::verify::<u64, u64>(claims),
            #[cfg(target_arch = "aarch64")]
            Kind::Neon => unsafe { neon::verify(claims) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx2 => unsafe { avx2::verify(claims) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx512 => unsafe { avx512::verify(claims) },
        }
    }

    /// [`vrf_lanes::roots`], of `self.width()` batches.
    pub fn vrf_roots(self, seed: &Seed, first: u64) -> [Value; 8] {
        match self.0 {
            Kind::Scalar => vrf_lanes::roots::<u64>(seed, first),
            #[cfg(target_arch = "aarch64")]
            Kind::Neon => unsafe { neon::vrf_roots(seed, first) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx2 => unsafe { avx2::vrf_roots(seed, first) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx512 => unsafe { avx512::vrf_roots(seed, first) },
        }
    }

    /// [`vrf_lanes::leaf_run`]
    pub fn vrf_leaves(
        self,
        seed: &Seed,
        batch: u64,
        skip: usize,
        count: usize,
        wanted: usize,
    ) -> (Value, Vec<Value>) {
        match self.0 {
            Kind::Scalar => vrf_lanes::leaf_run::<u64, u64>(seed, batch, skip, count, wanted),
            #[cfg(target_arch = "aarch64")]
            Kind::Neon => unsafe { neon::vrf_leaves(seed, batch, skip, count, wanted) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx2 => unsafe { avx2::vrf_leaves(seed, batch, skip, count, wanted) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx512 => unsafe { avx512::vrf_leaves(seed, batch, skip, count, wanted) },
        }
    }

    /// [`vrf_lanes::pairs`]
    pub fn vrf_pairs(self, below: &[Value]) -> Vec<Value> {
        match self.0 {
            Kind::Scalar => vrf_lanes::pairs::<u64>(below),
            #[cfg(target_arch = "aarch64")]
            Kind::Neon => unsafe { neon::vrf_pairs(below) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx2 => unsafe { avx2::vrf_pairs(below) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx512 => unsafe { avx512::vrf_pairs(below) },
        }
    }

    /// [`vrf_lanes::verify`], of `1..=self.width()` claims. Any other number of them is refused.
    pub fn vrf_verify(self, claims: &[vrf_lanes::Claim]) -> [bool; 8] {
        if claims.is_empty() || self.width() < claims.len() {
            return [false; 8];
        }
        match self.0 {
            Kind::Scalar => vrf_lanes::verify::<u64>(claims),
            #[cfg(target_arch = "aarch64")]
            Kind::Neon => unsafe { neon::vrf_verify(claims) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx2 => unsafe { avx2::vrf_verify(claims) },
            #[cfg(target_arch = "x86_64")]
            Kind::Avx512 => unsafe { avx512::vrf_verify(claims) },
        }
    }
}
