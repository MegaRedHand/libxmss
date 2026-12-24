import pathlib
import tempfile
import unittest

from check_cfg import problems

PACKAGE = '[package]\nname = "x"\n'


class CheckCfg(unittest.TestCase):
    def check(self, source, allowed=(), package=PACKAGE, build_script=False,
              name="kernels/a.rs"):
        with tempfile.TemporaryDirectory() as folder:
            crate = pathlib.Path(folder)
            (crate / "src/kernels").mkdir(parents=True)
            (crate / "src" / name).write_text(source)
            (crate / "Cargo.toml").write_text(package)
            if build_script:
                (crate / "build.rs").write_text("fn main() {}\n")
            return problems(crate, allowed)

    def test_plain_code(self):
        self.assertEqual(self.check("/// The configuration.\nfn f() { includes(env, path[0]) }\n"), [])

    def test_the_two_rotations_of_the_review(self):
        source = ("#[cfg(debug_assertions)]\nlet b1 = (a[6] ^ d1).rotate_left(44);\n"
                  "    #[cfg(not(debug_assertions))]\nlet b1 = (a[6] ^ d1).rotate_left(45);\n")
        self.assertEqual(self.check(source), [
            "src/kernels/a.rs:1: not on the reviewed list: #[cfg(debug_assertions)]",
            "src/kernels/a.rs:3: not on the reviewed list: #[cfg(not(debug_assertions))]"])

    def test_every_form(self):
        for line in ("#![cfg(test)]", "# [ cfg (test) ]", "if cfg!(test) {}", "core::cfg!(test)",
                     "#[cfg_attr(test, path = \"b.rs\")]", "use core::cfg as c;", "cfg_select! {}",
                     "debug_assert!(x);", "debug_assert_eq!(x, y);", "include!(\"../../b.rs\");",
                     "include_bytes!(\"b\")", "env!(\"X\")", "option_env!(\"X\")",
                     "#[path = \"../../b.rs\"]"):
            with self.subTest(line):
                self.assertEqual(len(self.check(line)), 1)

    def test_the_reviewed_list(self):
        line, entry = "    #[cfg(a)]\n", ("kernels/a.rs", "#[cfg(a)]")
        self.assertEqual(self.check(line, [entry]), [])
        self.assertEqual(len(self.check(line * 2, [entry])), 1)
        self.assertEqual(len(self.check("", [entry])), 1)
        self.assertEqual(len(self.check(line, [("b.rs", "#[cfg(a)]")])), 2)

    def test_architectures(self):
        for line, found in (('#[cfg(target_arch = "aarch64")]', 0), ('#[cfg(target_arch = "x86_64")]', 0),
                            ('#[cfg(target_arch = "riscv64")]', 1), ('#[cfg(not(target_arch = "x86_64"))]', 1)):
            with self.subTest(line):
                self.assertEqual(len(self.check(line)), 1)  # kernels/a.rs may not choose
                self.assertEqual(len(self.check(line, name="kernels/mod.rs")), found)

    def test_build_script(self):
        self.assertEqual(self.check("", build_script=True), ["the crate has a build script"])
        self.assertEqual(self.check("", package=PACKAGE + 'build = "b.rs"\n'),
                         ["the crate has a build script"])
        self.assertEqual(self.check("", package=PACKAGE + "build = false\n"), [])


if __name__ == "__main__":
    unittest.main()
