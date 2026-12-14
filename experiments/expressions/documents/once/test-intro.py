"""Exercise the optional proof expansion as an external command."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


HERE = Path(__file__).resolve().parent


class Intro(unittest.TestCase):
    def run_case(self, plan, source):
        with tempfile.TemporaryDirectory() as tmp:
            rules = Path(tmp) / "plan"
            program = Path(tmp) / "program.forms"
            rules.write_text(plan)
            program.write_text(source)
            return subprocess.run([sys.executable, HERE / "intro.py", rules, program],
                                  text=True, capture_output=True)

    def test_visible_rule(self):
        result = self.run_case("(claims Shape Accepted) (rule idle chosen)",
                               "(def tree () Shape idle)")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), [
            "(def tree () Shape idle)",
            "(prove treeProof () (Accepted tree) chosen)"])

    def test_named_child(self):
        result = self.run_case(
            "(claims Tree Built) (rule bit leaf atom) (rule combine join child child)",
            "(def part () Tree (bit red)) (def whole () Tree (combine part part))")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), [
            "(def part () Tree (bit red))",
            "(prove partProof () (Built part) (leaf red))",
            "(def whole () Tree (combine part part))",
            "(prove wholeProof () (Built whole) (join part part partProof partProof))"])

    def test_rejects_without_partial_result(self):
        good = "(claims T G) (rule a intro) (rule wrap certify child)"
        first = "(def demo () T a)"
        for plan, extra, error in [
            (good + " (rule a other)", "", "duplicate"),
            (good, "(def bad () T (wrap))", "arity"),
            (good, "(def bad () T (wrap missing))", "no rule"),
            (good, "(def bad ((x T)) T x)", "closed"),
            (good, "(use skip)", "closed"),
            (good, "(def demoProof () T demo)", "collision"),
            (good, "(def bad () T ())", "application"),
            (good, "(def bad () T (a))", "atom"),
            (good, "(def fn () T a)", "identifier"),
            ("(claims T G) (rule a compute)", "", "identifier"),
            (good, "(def bad () Q a)", "closed"),
            (good + " (rule b i inspect)", "", "rule"),
            ("", "", "claims")
        ]:
            with self.subTest(plan=plan, extra=extra):
                result = self.run_case(plan, first + extra)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")
                self.assertIn(error, result.stderr)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
