import Lake
open Lake DSL

-- Aeneas' Lean library, at the commit whose binary generates `Libxmss/Code/`.
require aeneas from git "https://github.com/AeneasVerif/aeneas.git" @
  "e70d34ee2348bcac07f69e6ae5b0c874781d2965" / "backends/lean"

-- The specification, v0.2.
require leanxmss from git "https://github.com/ethereum/lean-xmss-specs.git" @
  "85ea0cc29991a8fd3a25fc9ccba0f1282253f468" / "formal"

package «libxmss-verification»

@[default_target]
lean_lib «Libxmss» where
  -- Also the modules that nothing imports yet.
  globs := #[.andSubmodules `Libxmss]
