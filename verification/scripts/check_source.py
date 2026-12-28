"""Fails if a Lean source contains a way around the kernel or an unproven step.

Usage: python3 -I scripts/check_source.py lean     (from verification/)

Reads lakefile.lean, VrfVectors.lean, Libxmss.lean and Libxmss/**/*.lean, without their comments. The axiom check
sees most of these too, but only in the main theorems, and not `debug.skipKernelTC`: with it a wrong
proof has no axiom to report.

Aeneas' templates list the external functions as axioms, for us to copy and fill in. They are left
out, and nothing may import them.
"""
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))  # `python3 -I` leaves it out
from check_axioms import strip_comments

BANNED = re.compile(r"\bdebug\.[\w.]*|\b(?:sorry|admit|native_decide|axiom|implemented_by|extern"
                    r"|unsafe|skipKernelTC)\b|\w+_Template\b")
# strip_comments would take these for comments, and skip what follows them.
COMMENT_IN_STRING = re.compile(r'"[^"\n]*(?:--|/-)')


def problems(text):
    """The banned words, as (line, word)."""
    found = [(number, "comment marker after a quote")
             for number, line in enumerate(text.split("\n"), 1) if COMMENT_IN_STRING.search(line)]
    for number, line in enumerate(strip_comments(text).split("\n"), 1):
        found += [(number, word) for word in BANNED.findall(line)]
    return found


def main():
    root = pathlib.Path(sys.argv[1])
    paths = [root / "lakefile.lean", root / "VrfVectors.lean", root / "Libxmss.lean", *sorted(root.glob("Libxmss/**/*.lean"))]
    templates = {root / "Libxmss/Code" / f"{name}External_Template.lean" for name in ("Funs", "Types")}
    paths = [path for path in paths if path not in templates]
    bad = 0
    for path in paths:
        try:
            found = problems(path.read_text(encoding="utf-8"))
        except SystemExit as error:
            found = [(1, error)]
        for number, word in found:
            print(f"{path}:{number}: {word}")
        bad += len(found)
    if bad:
        sys.exit(f"{bad} banned words")
    print(f"{len(paths)} files, no banned words")


if __name__ == "__main__":
    main()
