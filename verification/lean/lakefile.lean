import Lake
open Lake DSL

-- Aeneas' Lean library, at the commit whose binary generates `Libxmss/Code/`.
require aeneas from git "https://github.com/AeneasVerif/aeneas.git" @
  "e70d34ee2348bcac07f69e6ae5b0c874781d2965" / "backends/lean"

-- The specification, v0.2.
require leanxmss from git "https://github.com/ethereum/lean-xmss-specs.git" @
  "85ea0cc29991a8fd3a25fc9ccba0f1282253f468" / "formal"

-- The specification of leanVRF. It comes with proofs about another library, which are not built here.
require «eth-xmss-formal» from git "https://github.com/ethereum/eth-xmss-vrf.git" @
  "26b64d1d7ca52ff4bb47c5c3f730883c9b9f37b2" / "formal"

package «libxmss-verification»

@[default_target]
lean_lib «Libxmss» where
  -- Also the modules that nothing imports yet.
  globs := #[.andSubmodules `Libxmss]

-- Compiled: the specification takes minutes when Lean interprets it.
lean_exe «vrf-vectors» where
  root := `VrfVectors
