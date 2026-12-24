//! leanXMSS signatures: [`scheme::keygen`], [`scheme::sign`] and [`scheme::verify`].
//!
//! One seed makes one key, and one leaf index signs one message. The caller must ensure both.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod hash;
pub mod keccak;
pub mod scheme;
pub mod sponge;
pub mod tree;
pub mod wots;
