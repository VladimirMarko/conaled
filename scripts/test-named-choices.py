"""Run after lake build Examples.NamedChoices in the project shell."""
import subprocess
import unittest


class Choices(unittest.TestCase):
    def invoke(self, program, *, success=True):
        result = subprocess.run(
            ["lake", "env", "lean", "--run", "scripts/NamedChoices.lean", *program.split()],
            text=True, capture_output=True, check=False,
        )
        self.assertEqual(result.returncode, 0 if success else 1, result.stdout + result.stderr)
        if success:
            return result.stdout
        self.assertEqual(result.stdout, "")
        return result.stderr

    def test_selection(self):
        self.assertIn("selected 2 : Fin 7", self.invoke("input n 2 return 7 n"))

    def test_independent(self):
        out = self.invoke("input n 7 take x n 3 take z x 1 return n x")
        self.assertIn("slot 1 x = 3 : Fin 7", out)
        self.assertIn("slot 2 z = 1 : Fin 3", out)
        self.assertIn("selected 3 : Fin 7", out)

    def test_guarded_slots(self):
        out = self.invoke(
            "input n 1 take a mux:n:1:2 1 take b mux:a:1:2 0 "
            "let off mux:b:2:1 let on mux:b:1:2 take c mux:a:off:on 0 "
            "take d mux:c:1:2 0 return succ:n mux:a:0:n"
        )
        self.assertIn("slot 3 c = 0 : Fin 1", out)
        self.assertIn("slot 4 d = 0 : Fin 1", out)
        self.assertIn("selected 1 : Fin 2", out)

    def test_shadowing(self):
        out = self.invoke(
            "input n 2 let old double:n take n old 1 let k succ:old return k old"
        )
        self.assertIn("slot 1 n = 1 : Fin 4", out)
        self.assertIn("selected 4 : Fin 5", out)

    def test_literal_cannot_be_a_name(self):
        msg = self.invoke("input 0 2 return 7 0", success=False)
        self.assertIn("token 2: expected identifier", msg)

    def test_earlier_guard(self):
        msg = self.invoke("input n 0 take a mux:n:1:2 1 take b 0 0 return 1 0", success=False)
        self.assertIn("token 7: a = 1 outside Fin 1", msg)

    def test_missing_argument(self):
        msg = self.invoke("input n 2 take a 3", success=False)
        self.assertIn("token 7: missing value", msg)

    def test_replay(self):
        text = self.invoke("input n 2 let k double:n take x succ:k 1 return succ:k x")
        self.assertIn('["input", "n", "2"', text)
        self.assertIn('("x", 5, 1)', text)
        self.assertIn("5, 1) :=", text)
        text = text.split("example : Admitted", 1)[0]
        for proof, expected in [
            (text, 0),
            (text.replace("5, 1) :=", "5, 0) :="), 1),
            (text.replace('("x", 5, 1)', '("x", 5, 0)'), 1),
            (text.replace('"n", "2"', '"n", "3"'), 1),
        ]:
            checked = subprocess.run(
                ["lake", "env", "lean", "-EhasSorry", "--stdin"], input=proof,
                text=True, capture_output=True, check=False,
            )
            self.assertEqual(checked.returncode, expected, checked.stdout + checked.stderr)

    def test_admission_certificate(self):
        body = "take x n succ:0 take y succ:x x return 2 y"
        text = self.invoke(f"input n 2 {body}")
        self.assertIn("slot 1 x = 1 : Fin 2", text)
        self.assertIn("slot 2 y = 1 : Fin 2", text)
        self.assertIn("selected 1 : Fin 2", text)
        msg = self.invoke(f"input n 1 {body}", success=False)
        self.assertIn("token 7: x = 1 outside Fin 1", msg)
        self.assertIn("example : Admitted", text)
        result = subprocess.run(
            ["lake", "env", "lean", "-EhasSorry", "--stdin"], input=text,
            text=True, capture_output=True, check=False,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_resolved_addresses(self):
        text = self.invoke("input x 4 let y succ:x take x y 2 return y x")
        self.assertIn("-- let succ($0)", text)
        self.assertIn("-- take x < $0 = 2", text)
        self.assertIn("-- return $0 < $1", text)
        self.assertIn("selected 2 : Fin 5", text)

if __name__ == "__main__":
    unittest.main()
