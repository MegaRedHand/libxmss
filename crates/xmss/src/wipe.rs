//! Overwrites the secrets of a key when it is dropped.
//!
//! Best effort: the compiler may have left other copies on the stack or in registers.
#![allow(unsafe_code)]

use std::sync::atomic::{Ordering, compiler_fence};

use crate::scheme::SecretKey;
use crate::signer::Keygen;

fn wipe(secret: &mut [u8; 32]) {
    for byte in secret {
        // SAFETY: `byte` is a valid reference. The volatile write is not optimized away.
        unsafe { std::ptr::write_volatile(byte, 0) };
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
