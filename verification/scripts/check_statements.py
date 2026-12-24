"""Fails if the statement of a main theorem, or a definition that it needs, is not the committed one.

Usage: python3 -I ../scripts/check_statements.py [--update]     (from verification/lean/)

The main theorems are the ones that Axioms.lean lists. `statements.lean` prints them, and the
committed copy is Statements.txt. `--update` (`make statements`) rewrites the copy: its diff is what
a reviewer must read, since a theorem that proves less still builds.
"""
import difflib
import pathlib
import subprocess
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))  # `python3 -I` leaves it out
from check_axioms import directives

COPY = pathlib.Path("Statements.txt")


def command(axioms):
    """The `#statements` for the theorems of Axioms.lean, by their full names."""
    names = []
    for number, identifier, candidates in directives(axioms):
        if len(candidates) != 1:
            sys.exit(f"line {number}: {identifier} may be any of {', '.join(candidates)}")
        names += candidates
    if not names:
        sys.exit("no #print axioms directives found")
    return "#statements " + " ".join(names) + "\n"


def changes(committed, printed):
    return "\n".join(difflib.unified_diff(committed.split("\n"), printed.split("\n"),
                                          "committed", "proven", lineterm=""))


def main():
    source = pathlib.Path(__file__).with_name("statements.lean").read_text(encoding="utf-8")
    source += command(pathlib.Path("Axioms.lean").read_text(encoding="utf-8"))
    lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if lean.returncode or not lean.stdout.strip():
        sys.exit(f"{lean.stdout}\nLean could not print the statements")
    if "--update" in sys.argv:
        COPY.write_text(lean.stdout, encoding="utf-8")
    elif diff := changes(COPY.read_text(encoding="utf-8"), lean.stdout):
        sys.exit(f"{diff}\nthe statements changed: if they should, run `make statements`")
    print("the statements are the committed ones")


if __name__ == "__main__":
    main()
