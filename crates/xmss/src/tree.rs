//! The Merkle tree over the one-time keys.

use alloc::vec::Vec;

use crate::hash::{Hash, N, SURROGATE, Seed, TREE, address, hash_at, secrets, th2};
use crate::wots::leaf;

/// The height of the tree.
pub const HEIGHT: u32 = 32;
/// The bytes of a path.
pub const PATH_LEN: usize = 32 * N;

/// Node `j` of level `z`, from its children.
pub fn node(p: &Hash, z: u32, j: u32, left: &Hash, right: &Hash) -> Hash {
    th2(p, &address(TREE, 0, z, j), left, right)
}

/// The root, from the leaf at index `e` and its path.
pub fn climb(p: &Hash, leaf: Hash, e: u32, path: &[u8; PATH_LEN]) -> Hash {
    let mut value = leaf;
    let mut index = e;
    let mut z = 0;
    while z < HEIGHT {
        let sibling = hash_at(path, z as usize * N);
        let parent = index / 2;
        value = if index & 1 == 0 {
            node(p, z + 1, parent, &value, &sibling)
        } else {
            node(p, z + 1, parent, &sibling, &value)
        };
        index = parent;
        z += 1;
    }
    value
}

/// The `count` leaves from index `first` on.
pub fn leaves(p: &Hash, seed: &Seed, first: u32, count: u32) -> Vec<Hash> {
    let mut out = Vec::new();
    let mut j = 0;
    while j < count {
        out.push(leaf(p, seed, first + j));
        j += 1;
    }
    out
}

/// The nodes of level `z` from index `first` on, from the level below them.
pub fn level_above(p: &Hash, z: u32, first: u32, low: &[Hash]) -> Vec<Hash> {
    let mut out = Vec::new();
    let half = low.len() / 2;
    let mut j = 0;
    while j < half {
        out.push(node(p, z, first + j as u32, &low[2 * j], &low[2 * j + 1]));
        j += 1;
    }
    out
}

/// Node `j` of level `height`, from the leaves below it.
pub fn subtree_root(p: &Hash, seed: &Seed, height: u32, j: u32) -> Hash {
    let first = j << height;
    let mut level = leaves(p, seed, first, 1 << height);
    let mut z = 0;
    while z < height {
        z += 1;
        level = level_above(p, z, first >> z, &level);
    }
    level[0]
}

/// The surrogate of node 1 of level `z`, for the leaf indices that a pruned key does not hold.
pub fn surrogate(p: &Hash, seed: &Seed, z: u32) -> Hash {
    secrets(p, &address(SURROGATE, 0, z, 1), seed)
}
