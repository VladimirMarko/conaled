"""Run with Examples.SharedChoices built in the project shell."""
import subprocess
import unittest


class Obligations(unittest.TestCase):
    def invoke(self, args, code=0):
        p = subprocess.run(
            ["lake", "env", "lean", "--run", "scripts/ChoiceObligations.lean", *args.split()],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(p.returncode, code, p.stdout + p.stderr)
        if code:
            self.assertEqual(p.stdout, "")
            return p.stderr
        return p.stdout

    def replay(self, out, *, succeeds=True):
        checked = subprocess.run(
            ["lake", "env", "lean", "-EhasSorry", "--stdin"],
            input=out, text=True, capture_output=True, check=False,
        )
        self.assertEqual(checked.returncode == 0, succeeds, checked.stdout + checked.stderr)

    def test_uniform(self):
        out = self.invoke("emit family n given v below succ:n let k double:n take a succ:n v return succ:k a")
        self.assertIn("theorem admitted : Uniform", out)
        self.assertIn("v < (n + 1)", out)
        self.assertIn("v < ((2 * n) + 1)", out)
        self.replay(out)

    def test_refutation(self):
        src = "family n given v below succ:n take a succ:n v take b n a return 0 0"
        out = self.invoke("refute 3 3 " + src)
        self.assertIn("¬ Uniform", out)
        self.assertIn('("a", 4, 3)', out)
        self.assertIn('14 (some "b") 3 3', out)
        self.replay(out)

    def test_domain(self):
        src = "family n given v below succ:n return succ:n v"
        self.assertIn("token 6", self.invoke("refute 2 3 " + src, 1))
        self.assertIn("successful selection", self.invoke("refute 2 1 " + src, 1))

    def test_two_choices(self):
        src = ("family n given v below succ:n take a succ:n v take b succ:n n "
               "let upper succ:b take c mux:a:1:upper a let k double:n return succ:k c")
        out = self.invoke("emit " + src)
        self.replay(out)
        self.replay(out.replace("v < ((2 * n) + 1)", "0 < (n + 1)"), succeeds=False)
        run = self.invoke("at 3 1 " + src)
        self.assertIn("selected 1 : Fin 7", run)
        self.assertIn("accepted c = 1 : Fin 4", run)

    def test_unproved(self):
        src = "family n given v below succ:n return n 0"
        self.replay(self.invoke("emit " + src), succeeds=False)
        self.replay(self.invoke("refute 0 0 " + src))

    def test_failed_guard(self):
        msg = self.invoke(
            "at 3 3 family n given v below succ:n take a succ:n v take b n a return 0 0",
            code=1,
        )
        self.assertIn("accepted a = 3 : Fin 4", msg)
        self.assertIn("token 14: b = 3 outside Fin 3", msg)

    def test_shared_shadow(self):
        src = "family n given v below succ:n let saved v let v succ:v return v saved"
        proof = self.invoke("shared " + src)
        self.assertIn("u0 = v", proof)
        self.assertIn("u1 = (v + 1)", proof)
        self.assertIn("u0 < u1", proof)
        self.replay(proof)
        self.replay(proof.replace("u0 < u1", "u1 < u1"), succeeds=False)
        self.replay(proof.replace('"v", "saved"]', '"v", "v"]'), succeeds=False)

    def test_shared_guards(self):
        src = ("family n given v below succ:n let w mux:v:n:v "
               "take a succ:n w take b succ:w a take c succ:a w return succ:w c")
        proof = self.invoke("shared " + src)
        self.assertEqual(proof.count("if v = 0 then n else v"), 1)
        self.assertIn("u3 = u0", proof)
        self.replay(proof)

    def test_shared_mux(self):
        src = "family n given v below succ:n " + 6 * "let v mux:v:v:v " + "return succ:n v"
        proof = self.invoke("shared " + src)
        self.assertEqual(proof.count("if "), 6)
        self.assertIn("u5 < (n + 1)", proof)
        self.replay(proof)

    def test_shared_counterexample(self):
        src = "family n given v below succ:n take a succ:n v let v succ:a return v v"
        proof = self.invoke("refute-shared 3 1 " + src)
        self.assertIn('("a", 4, 1)', proof)
        self.assertIn("16 (none) 2 2", proof)
        self.replay(proof)
        self.replay(proof.replace("16 (none)", "15 (none)"), succeeds=False)
        self.assertIn("token 6", self.invoke("refute-shared 3 4 " + src, 1))


if __name__ == "__main__":
    unittest.main()
