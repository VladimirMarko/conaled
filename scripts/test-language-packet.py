"""Run after lake build Examples.LanguagePacket, inside the project shell."""
import subprocess
import unittest


class PacketCLI(unittest.TestCase):
    def invoke(self, source, success=True):
        result = subprocess.run(
            ["lake", "env", "lean", "--run", "scripts/LanguagePacket.lean", "2", *source.split()],
            text=True, capture_output=True, check=False,
        )
        self.assertEqual(result.returncode == 0, success, result.stdout + result.stderr)
        return result.stdout if success else result.stderr

    def test_shadowing(self):
        output = self.invoke("input x let y double x let x succ y second x")
        for line in ["resolved succ(double($0))", "selected 6 : Fin 8",
                     "proof secondProof .source (.successor (.double (.var m)))",
                     "target split(pack(succ(double($0))))", "DOUBLE", "SUCC"]:
            self.assertIn(line, output)

    def test_replay(self):
        evidence = self.invoke("input v let w double v let x succ w second x")
        wrong = evidence.replace("some ⟨6, ⟨6,", "some ⟨6, ⟨0,")
        self.assertNotEqual(wrong, evidence)
        for text, success in [(evidence, True), (wrong, False)]:
            checked = subprocess.run(
                ["lake", "env", "lean", "--stdin"], input=text,
                text=True, capture_output=True, check=False,
            )
            self.assertEqual(checked.returncode == 0, success, checked.stdout + checked.stderr)

    def test_reverse_order(self):
        output = self.invoke("input x let x succ x let y double x second y")
        self.assertIn("resolved double(succ($0))", output)
        self.assertIn("selected 7 : Fin 9", output)

    def test_unused_binder(self):
        self.assertIn("resolved $0", self.invoke("input x let y double x second x"))

    def test_unknown(self):
        self.assertIn("token 6: unknown name y", self.invoke("input x let y double y second x", False))

    def test_trailing(self):
        self.assertIn("token 5", self.invoke("input x second x garbage", False))


if __name__ == "__main__":
    unittest.main()
