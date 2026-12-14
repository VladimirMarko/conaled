"""Exercise editable proof proposals and independent replay."""
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path("experiments/interpretations")
SUGGEST = Path(__file__).with_name("Suggest.lean")


class Suggestions(unittest.TestCase):
    def setUp(self):
        out = tempfile.TemporaryDirectory()
        self.addCleanup(out.cleanup)
        self.root = Path(out.name)
        self.script = self.root / "test.proofs"

    def run_cli(self, tool, *args, ok=True):
        p = subprocess.run(["lake", "env", "lean", "--run", tool, *args],
                           capture_output=True, text=True)
        self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
        if not ok:
            self.assertFalse(p.stdout)
        return p.stdout, p.stderr

    def propose(self, client, text, fuel=8, ok=True):
        self.script.write_text(text)
        return self.run_cli(SUGGEST, ROOT / f"{client}.maps", self.script, str(fuel), ok=ok)

    def test_exact_and_editable(self):
        explicit = (ROOT / "spin.proofs").read_text()
        blank = explicit.split("first\n")[0] + "first\nsecond\n"
        result, report = self.propose("spin", blank)
        self.assertIn("send spinBack alternate\n", result)
        self.assertIn("flipped", report)
        self.assertIn("alternate", report)
        self.assertIn("send spinBack flipped uses [flipBack]", report)
        self.assertIn("send spinBack alternate uses [alternate]", report)
        self.assertEqual(result.replace("send spinBack alternate", "send spinBack flipped"),
                         explicit)
        self.script.write_text(result.replace("law alternate", "law renamed"))
        _, stale = self.run_cli("scripts/Derive.lean", ROOT / "spin.maps",
                                self.script, "check", "goal", "test", ok=False)
        self.assertIn("unknown name alternate", stale)

    def test_align(self):
        explicit = (ROOT / "turn.proofs").read_text()
        blank = explicit.split("first\n")[0] + "first\nsecond\n"
        result, _ = self.propose("turn", blank)
        self.assertEqual(explicit, result)
        _, miss = self.propose("turn", blank, fuel=6, ok=False)
        self.assertIn("no proposal for back", miss)

    def test_reversal(self):
        explicit = (ROOT / "turn.proofs").read_text()
        blank = explicit.split("reverse undoMix")[0] + "first\nsecond\n"
        result, report = self.propose("turn", blank)
        self.assertIn("reverse auto0 recover\n", result)
        self.assertIn("reverse auto1 fixed\n", result)
        self.assertIn("align back auto0 ", report)
        self.assertIn("align base auto1 ", result)
        self.script.write_text(result)
        answer, _ = self.run_cli("scripts/Derive.lean", ROOT / "turn.maps",
                                 self.script, "check", "goal", "changed")
        self.assertIn("recover", answer)

    def test_two_facts(self):
        text = (ROOT / "spin.proofs").read_text().split("first\n")[0]
        split = text.replace("law fixedBack", "law auto0").replace(
            "return fixed:z\nreturn x", "return fixed:z\nreturn fixed:x\n"
            "law part\nreturn x\nreturn fixed:x")
        result, report = self.propose("spin", split + "first\nsecond\n")
        self.assertIn("reverse auto1 part\nchain auto2 auto0 auto1\n", result)
        self.assertIn("send twiceBack auto2\n", result)
        self.assertIn("uses [auto0, part]", report)
        self.script.write_text(result)
        self.run_cli("scripts/Derive.lean", ROOT / "spin.maps", self.script,
                     "check", "goal", "test")

    def test_keep_explicit(self):
        _, error = self.propose("turn", (ROOT / "turn.proofs").read_text(), ok=False)
        self.assertIn("expected empty", error)

    def test_weak(self):
        text = (ROOT / "weak.proofs").read_text().split("first\n")[0]
        _, miss = self.propose("turn", text + "first\nsecond\n", ok=False)
        self.assertIn("no proposal for base", miss)
        _, agree = self.run_cli("scripts/Derive.lean", ROOT / "turn.maps", self.script,
                                "counter", "goal", "changed", "0", "0", ok=False)
        self.assertIn("both results agree", agree)
        proof, _ = self.run_cli("scripts/Derive.lean", ROOT / "turn.maps", self.script,
                                "counter", "goal", "basic", "0", "0")
        self.assertIn(".counter 0 0 2 0", proof)

    def test_addition(self):
        plan = (ROOT / "plus.plan").read_text()
        blank = plan.split("first\n")[0] + "first\nsecond\n"
        result, _ = self.propose("plus", blank)
        expected, _ = self.run_cli("scripts/Derive.lean", "expand", ROOT / "plus.maps",
                                   ROOT / "plus.plan", "8")
        self.assertEqual(result, expected)


    def test_used_chain(self):
        split = (ROOT / "split.ask").read_text()
        result, _ = self.propose("spin", split)
        self.script.write_text(result)
        proved, _ = self.run_cli("scripts/Derive.lean", ROOT / "spin.maps",
                                 self.script, "check", "goal", "test")
        self.assertIn("target intoFixed outOfFixed stopped", proved)
        for start, end, model in [("intoFixed", "outOfFixed", "missingInto"),
                                  ("outOfFixed", "fixedBack", "missingOut")]:
            smaller = split[:split.index("law " + start)] + split[split.index("law " + end):]
            _, miss = self.propose("spin", smaller, ok=False)
            self.assertIn("no proposal for spinBack", miss)
            neg, _ = self.run_cli("scripts/Derive.lean", ROOT / "four.maps", self.script,
                                  "counter", "goal", model, "0", "0")
            self.assertIn(".counter 0 0 2 0", neg)


if __name__ == "__main__":
    unittest.main()
