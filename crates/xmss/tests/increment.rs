//! The signer's step from one randomizer to the next. A wrong carry can make its search endless,
//! which this file, the first that Cargo runs, reports before `scheme.rs` hangs.

use libxmss::wots::increment;

/// `r` with its last bytes replaced.
fn ending(end: &[u8]) -> [u8; 20] {
    let mut r = [7; 20];
    r[20 - end.len()..].copy_from_slice(end);
    r
}

#[test]
fn increments_with_carry() {
    for (before, after) in [
        (ending(&[0]), ending(&[1])),
        (ending(&[254]), ending(&[255])),
        (ending(&[3, 255]), ending(&[4, 0])),
        (ending(&[254, 255, 255]), ending(&[255, 0, 0])),
        ([255; 20], [0; 20]),
    ] {
        assert_eq!(increment(before), after);
    }
}
