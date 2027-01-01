import unittest

from planted_bugs import (ARM, FUNS, INSTRUCTIONS, INTEL, LEAN, PROOF, PROOF_X86_64, ROOT, RUST, X86_64,
                          needed, partial, replace)


class PlantedBugs(unittest.TestCase):
    def test_every_bug_can_be_planted(self):
        bugs = [(what, file, "", old, new) for what, file, old, new in RUST]
        for folder, proofs, models in ((LEAN, PROOF, ARM), (X86_64, PROOF_X86_64, INTEL)):
            bugs += [(what, f"{folder}/{FUNS}", *bug) for what, _, *bug in proofs]
            bugs += [(what, f"{folder}/{INSTRUCTIONS}", *bug) for what, *bug in models]
        for what, file, where, old, new in bugs:
            with self.subTest(what):
                source = (ROOT / file).read_text(encoding="utf-8")
                self.assertNotIn(replace(source, old, new, where), (None, source))

    def test_only_in_the_definition(self):
        source = "\ndef a : N := 1\n\n/-- b -/\ndef a.b : N := 1\n\n/-- c -/\ndef c := 1 + 1\n"
        self.assertEqual(replace(source, "1", "2", "a.b"), source.replace("a.b : N := 1", "a.b : N := 2"))
        self.assertIsNone(replace(source, "1", "2", "c"))
        self.assertIsNone(replace(source, "1", "2", "d"))

    def test_rounds_in_registers_need_32_registers(self):
        bugs = [what for what, file, *_ in RUST if needed(what, file, "") == {"arm64", "avx512f"}]
        self.assertEqual(len(bugs), 2)

    def test_only_a_cpu_without_avx512_may_skip_instructions(self):
        self.assertEqual(partial("x86_64", {"x86_64", "avx2"}), "--partial")
        self.assertEqual(partial("x86_64", {"x86_64", "avx2", "avx512f"}), "")
        self.assertEqual(partial("arm64", {"arm64"}), "")


if __name__ == "__main__":
    unittest.main()
