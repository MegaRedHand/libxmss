"""Fails if the crate can compile to something else than the code that Charon translates.

Usage: python3 -I scripts/check_cfg.py ../crates/xmss     (from verification/)

Charon sees one configuration. Rejects what makes the code depend on it: `cfg` in any form
(`#[cfg]`, `cfg!`, `cfg_attr`, `cfg_select!`) and `debug_assert!`, code or values from outside
`src/` (`include!`, `env!`, `#[path]`), and a build script. It also rejects them in comments, which
is simpler than telling comments apart.
"""
import collections
import pathlib
import re
import sys
import tomllib

# The reviewed exceptions: (file in src/, the whole line without its indentation), once for each
# time that the line may appear. Each one needs a model extracted in both of its cases.
ALLOWED = []

# Lines that choose the code of an architecture, in the files that may do so. There is a model for
# each of the two architectures. On another one, the engine is the scalar kernel, and no model says so.
ARCHITECTURE = re.compile(r'#\[cfg\((target_arch = "(aarch64|x86_64)"'
                          r'|any\(target_arch = "aarch64", target_arch = "x86_64"\))\)\]')
PER_ARCHITECTURE = {"dispatch.rs", "kernels/mod.rs"}

SUSPECT = re.compile(r"\bcfg|\bdebug_assert|\binclude\w*\s*!|\benv\s*!|\boption_env\b"
                     r"|\[\s*path\s*=")


def problems(crate, allowed):
    found, left = [], collections.Counter(allowed)
    for path in sorted((crate / "src").rglob("*.rs")):
        name = path.relative_to(crate / "src").as_posix()
        for number, line in enumerate(path.read_text(encoding="utf-8").split("\n"), 1):
            if name in PER_ARCHITECTURE and ARCHITECTURE.fullmatch(line.strip()):
                continue
            if SUSPECT.search(line):
                if left[name, line.strip()]:
                    left[name, line.strip()] -= 1
                else:
                    found.append(f"src/{name}:{number}: not on the reviewed list: {line.strip()}")
    found += [f"on the reviewed list, but not in the code: {entry}" for entry in left.elements()]
    package = tomllib.loads((crate / "Cargo.toml").read_text(encoding="utf-8"))["package"]
    if (crate / "build.rs").exists() or package.get("build"):
        found.append("the crate has a build script")
    return found


def main():
    crate = pathlib.Path(sys.argv[1])
    if not (crate / "src/lib.rs").exists():
        sys.exit(f"no crate in {crate}")
    if found := problems(crate, ALLOWED):
        sys.exit("\n".join(found))
    print("the code depends on nothing but the architecture")


if __name__ == "__main__":
    main()
