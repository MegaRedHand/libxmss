//! [`Refused`] as an error. Apart from it, since Aeneas does not translate formatting.

use std::fmt;

use crate::signer::Refused;

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Refused::OutOfRange => "the key does not hold this leaf index",
            Refused::Used => "this leaf index may have signed before",
            Refused::NoRandomizer => "no randomizer gives a valid signature",
        })
    }
}

impl std::error::Error for Refused {}
