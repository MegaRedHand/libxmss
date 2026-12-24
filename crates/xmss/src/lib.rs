//! leanXMSS signatures.
//!
//! * [`signer`]: the fast API.
//! * [`scheme`]: the same scheme in simple code, one hash at a time.
//!
//! The hidden modules are the parts, public for the tests only.
//!
//! One seed makes one key, and one leaf index signs one message. The caller must ensure both.
#![deny(unsafe_code)]

#[doc(hidden)]
pub mod dispatch;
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
mod wipe;
#[doc(hidden)]
pub mod wots;
