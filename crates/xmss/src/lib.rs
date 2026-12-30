//! leanXMSS signatures.
//!
//! * [`signer`]: the fast API.
//! * [`scheme`]: the same scheme in simple code, one hash at a time.
//! * [`vrf`]: leanVRF, which goes with it.
//!
//! The hidden modules are the parts, public for the tests only.
//!
//! What handles a secret needs at least 128 KiB of free stack, which it zeroes at the end.
//!
//! One seed makes one key, and one leaf index signs one message. The caller must ensure both.
#![deny(unsafe_code)]

#[doc(hidden)]
pub mod dispatch;
mod error;
#[doc(hidden)]
pub mod hash;
#[doc(hidden)]
pub mod keccak;
mod kernels;
mod lanes;
mod parallel;
pub mod scheme;
pub mod signer;
#[doc(hidden)]
pub mod sponge;
#[doc(hidden)]
pub mod tree;
pub mod vrf;
mod vrf_lanes;
mod wipe;
#[doc(hidden)]
pub mod wots;
