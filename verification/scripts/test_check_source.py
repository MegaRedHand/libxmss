import unittest

from check_source import problems


class CheckSource(unittest.TestCase):
    def test_plain_proofs(self):
        self.assertEqual(problems("set_option maxHeartbeats 1000000 in\n"
                                  "theorem external : axioms = externals := by simp\n"), [])

    def test_banned_words(self):
        for line, word in [("theorem x : 1 = 2 := by sorry", "sorry"), ("  (sorry)", "sorry"),
                           ("  admit", "admit"), ("  native_decide", "native_decide"),
                           ("axiom x : False", "axiom"),
                           ("@[implemented_by f] def g := 1", "implemented_by"),
                           ('@[extern "f"] def g := 1', "extern"), ("unsafe def f := 1", "unsafe"),
                           ("set_option debug.skipKernelTC true in", "debug.skipKernelTC"),
                           ("set_option debug.byAsSorry true", "debug.byAsSorry"),
                           ("import Libxmss.Code.FunsExternal_Template", "FunsExternal_Template"),
                           ("  opts.set `debug.skipKernelTC true", "debug.skipKernelTC")]:
            with self.subTest(line):
                self.assertEqual(problems(f"\n{line}\n"), [(2, word)])

    def test_comments_are_ignored(self):
        self.assertEqual(problems("-- sorry\n/- axiom\nunsafe -/\n/-- No `sorry`. -/ def x := 1\n"),
                         [])
        self.assertEqual(problems("/- a -/ sorry -- b\n"), [(1, "sorry")])

    def test_what_only_looks_like_a_comment(self):
        for line in ('def x := "--" ++ sorry', 'def x := "/-" ++ sorry ++ "-/"'):
            with self.subTest(line):
                self.assertEqual(problems(line)[0], (1, "comment marker after a quote"))
        for text in ("/- /- -/ sorry -/ sorry", "/- sorry"):
            with self.subTest(text), self.assertRaises(SystemExit):
                problems(text)


if __name__ == "__main__":
    unittest.main()
