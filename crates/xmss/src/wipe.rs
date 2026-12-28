//! Overwrites the secrets of a key when it is dropped, and what an operation left on the stack.
//!
//! Best effort: copies may stay in registers, or where the caller moved a key from. A debug build leaves more.
#![allow(unsafe_code)]

use std::mem::MaybeUninit;
use std::sync::atomic::{Ordering, compiler_fence};

use crate::scheme::SecretKey;
use crate::signer::Keygen;
use crate::vrf::Tree;

fn wipe(secret: &mut [u8; 32]) {
    for byte in secret {
        // SAFETY: `byte` is a valid reference. The volatile write is not optimized away.
        unsafe { std::ptr::write_volatile(byte, 0) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// More than the stack that an operation leaves secrets on: under 90 KB, for a signature with AVX-512.
/// `tests/stack.rs` finds what lies deeper.
const DEPTH: usize = 128 << 10;

/// Overwrites the stack below the function that holds this, when that function returns. So the secrets must
/// be in the frames of the functions it calls, which are not to be inlined into it.
pub(crate) struct WipeStack;

impl Drop for WipeStack {
    fn drop(&mut self) {
        wipe_stack();
    }
}

#[inline(never)]
fn wipe_stack() {
    let mut below = [const { MaybeUninit::<u64>::uninit() }; DEPTH / 8];
    for word in &mut below {
        // SAFETY: `word` is a valid reference. The volatile write is not optimized away.
        unsafe { std::ptr::write_volatile(word, MaybeUninit::new(0)) };
    }
    compiler_fence(Ordering::SeqCst);
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        wipe(&mut self.seed);
        wipe(&mut self.prf);
    }
}

impl Drop for Keygen {
    fn drop(&mut self) {
        wipe(&mut self.seed);
        wipe(&mut self.prf);
    }
}

impl Drop for Tree {
    fn drop(&mut self) {
        wipe(&mut self.seed);
    }
}
