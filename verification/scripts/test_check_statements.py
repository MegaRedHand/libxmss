"""Tests of check_statements.py. A stand-in for `lake` prints what Lean would."""
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

SCRIPT = pathlib.Path(__file__).resolve().with_name("check_statements.py")
AXIOMS = "import M\n\nopen N in\n#print axioms x.spec\nopen N in\n#print axioms y.spec\n"
X = "N.x.spec (a : ℕ) :\n  f a = N.state a\n"
Y = "N.y.spec (a : ℕ) (h : 0 < a) : g a = a\n"
STATE = "def N.state : ℕ → ℕ :=\nfun a => a + 1\n"


class CheckStatements(unittest.TestCase):
    def run_script(self, committed, printed, *args, axioms=AXIOMS, code=0):
        with tempfile.TemporaryDirectory() as name:
            folder = pathlib.Path(name)
            (folder / "Axioms.lean").write_text(axioms, encoding="utf-8")
            (folder / "Statements.txt").write_text(committed, encoding="utf-8")
            (folder / "printed").write_text(printed, encoding="utf-8")
            (folder / "lake").write_text(f"#!/bin/sh\ntail -n 1 > input\ncat printed\nexit {code}\n")
            (folder / "lake").chmod(0o755)
            env = os.environ | {"PATH": f"{folder}:{os.environ['PATH']}"}
            done = subprocess.run([sys.executable, "-I", "-B", SCRIPT, *args], cwd=folder, env=env,
                                  capture_output=True, encoding="utf-8")
            self.assertNotIn("Traceback", done.stderr)
            asked = folder / "input"
            self.asked = asked.read_text() if asked.exists() else ""
            self.copy = (folder / "Statements.txt").read_text(encoding="utf-8")
            return done.returncode, done.stderr

    def test_the_same(self):
        self.assertEqual(self.run_script(X + Y + STATE, X + Y + STATE), (0, ""))
        self.assertEqual(self.asked, "#statements N.x.spec N.y.spec\n")

    def test_changes(self):
        good = X + Y + STATE
        for what, printed, line in [
                ("a new hypothesis", good.replace("(a : ℕ) :\n", "(a : ℕ) (h : a = 0) :\n"),
                 "+N.x.spec (a : ℕ) (h : a = 0) :"),
                ("a weaker conclusion", good.replace("f a = N.state a", "True"), "+  True"),
                ("another definition", good.replace("a + 1", "0"), "+fun a => 0"),
                ("a missing theorem", X + STATE, "-" + Y.strip()),
                ("a new theorem", good + "N.z.spec : True\n", "+N.z.spec : True")]:
            with self.subTest(what):
                code, error = self.run_script(good, printed)
                self.assertEqual(code, 1)
                self.assertIn(line, error.splitlines())
                self.assertEqual(self.copy, good)

    def test_update(self):
        self.assertEqual(self.run_script(X, X + Y, "--update"), (0, ""))
        self.assertEqual(self.copy, X + Y)

    def test_lean_fails(self):
        for args in ([], ["--update"]):
            error = "<stdin>:36:0: error: missing theorem: N.y.spec\n"
            self.assertEqual(self.run_script(X, error, *args, code=1)[0], 1)
            self.assertEqual(self.run_script(X, "", *args)[0], 1)
            self.assertEqual(self.copy, X)

    def test_no_theorems(self):
        self.assertEqual(self.run_script("", "", axioms="import M\n")[0], 1)


if __name__ == "__main__":
    unittest.main()
