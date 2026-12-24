//! Keccak-256 and SHAKE256, absorbing and squeezing one byte at a time.

use crate::keccak::{State, keccak_f};

/// The bytes of a block.
pub const RATE: usize = 136;

/// A sponge that has absorbed or squeezed `at` bytes of its current block, `at < RATE` between
/// absorbed bytes.
pub struct Sponge {
    state: State,
    at: usize,
}

/// XORs `byte` into byte `at` of the state.
fn xor_byte(state: &mut State, at: usize, byte: u8) {
    state[at / 8] ^= (byte as u64) << (8 * (at % 8) as u32);
}

/// Byte `at` of the state.
fn byte_at(state: &State, at: usize) -> u8 {
    (state[at / 8] >> (8 * (at % 8) as u32)) as u8
}

impl Sponge {
    pub fn new() -> Sponge {
        Sponge {
            state: [0; 25],
            at: 0,
        }
    }

    /// Absorbs `data`. Absorbing two inputs in turn is absorbing their concatenation.
    pub fn absorb(mut self, data: &[u8]) -> Sponge {
        let mut i = 0;
        while i < data.len() {
            xor_byte(&mut self.state, self.at, data[i]);
            self.at += 1;
            if self.at == RATE {
                self.state = keccak_f(&self.state);
                self.at = 0;
            }
            i += 1;
        }
        self
    }

    /// Pads the last block, whose first padding byte is `first`, and permutes it.
    fn pad(mut self, first: u8) -> Sponge {
        xor_byte(&mut self.state, self.at, first);
        xor_byte(&mut self.state, RATE - 1, 0x80);
        Sponge {
            state: keccak_f(&self.state),
            at: 0,
        }
    }

    /// Fills `out` with the next bytes of the padded sponge.
    fn squeeze<const L: usize>(mut self) -> [u8; L] {
        let mut out = [0; L];
        let mut i = 0;
        while i < L {
            if self.at == RATE {
                self.state = keccak_f(&self.state);
                self.at = 0;
            }
            out[i] = byte_at(&self.state, self.at);
            self.at += 1;
            i += 1;
        }
        out
    }

    /// The first `L` bytes of the Keccak-256 digest of what was absorbed, `L <= 32`.
    pub fn keccak256<const L: usize>(self) -> [u8; L] {
        self.pad(0x01).squeeze()
    }

    /// The first `L` bytes of the SHAKE256 output of what was absorbed.
    pub fn shake256<const L: usize>(self) -> [u8; L] {
        self.pad(0x1f).squeeze()
    }
}

impl Default for Sponge {
    fn default() -> Sponge {
        Sponge::new()
    }
}
