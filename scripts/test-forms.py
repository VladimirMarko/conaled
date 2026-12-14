"""Test the untrusted expression front end through the public commands."""
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("forms.py")
CASES = Path("experiments/expressions")
GOOD = """(use Point Equal same low)
(def keep ((x Point)) Point x)
(prove check () (Equal Point (keep low) low) (same Point low))
"""


class Forms(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.source = Path(root.name, "case.forms")
        self.target = self.source.with_suffix(".lean")

    def invoke(self, text, mode="check", ok=True, explicit=False):
        self.source.write_text(text)
        args = ["python3", SCRIPT, mode, self.source]
        if mode == "replay":
            args.append(self.target)
        if explicit:
            args.append("--explicit")
        p = subprocess.run(args, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
        return p.stdout + p.stderr

    def test_identity(self):
        self.assertIn("AuthorText.user_check", self.invoke(GOOD))
        generated = self.invoke(GOOD, "emit")
        self.assertIn("user_keep", generated)
        self.target.write_text(generated)
        self.invoke(GOOD, "replay")
        self.assertIn("stale", self.invoke(GOOD + "\n", "replay", False))

    def test_reject(self):
        for text in ("(use foo.bar)", "(use x) #eval", "(use sorry!)",
                     "(def o () Truth o)", "(use Point) (def a () Point x)",
                     "(use Point) (def a ((x Point) (x Point)) Point x)"):
            with self.subTest(text=text):
                self.assertIn("line ", self.invoke(text, "emit", False))

    def test_scope(self):
        # Later declarations are unavailable to an earlier one.
        self.assertIn("unknown name", self.invoke(
            "(use Point) (def first () Point second) (use low) (def second () Point low)",
            "emit", False))
        self.assertIn("duplicate", self.invoke(
            "(use Point low) (def first ((low Point)) Point low)", "emit", False))
        self.assertIn("unknown name", self.invoke(
            GOOD + "(def escaped () Point x)", "emit", False))
        self.assertIn("error", self.invoke(
            "(use Point absent) (def x () Point absent)", ok=False))

    def test_checked(self):
        case = (CASES / "finite.forms").read_text()
        self.assertIn("user_staged", self.invoke(case))
        for before, after in [
                ("(follow shift)", "(follow identity)"),
                ("(follow shift)", "(follow swap)"),
                ("swap left initial) high", "swap left initial) low")]:
            self.assertIn(before, case)
            self.assertIn("error", self.invoke(case.replace(before, after), ok=False))

    def test_explicit(self):
        text = "(use Point Number low) (def view () Number low)"
        self.assertIn("Fin.val", self.invoke(text, explicit=True))
        self.assertIn("error", self.invoke(
            "(use Point Number) (def view ((x Number)) Point x)", ok=False))

    def test_enclosure(self):
        for name in ("enclosure", "parameters"):
            case = (CASES / f"{name}.forms").read_text()
            self.assertIn("user_common", self.invoke(case))
        bad = case.replace("Different Box", "Equal Box")
        self.assertNotEqual(case, bad)
        self.target.write_text(self.invoke(bad, "emit"))
        self.assertIn("error", self.invoke(bad, "replay", ok=False))

    def test_edited_target(self):
        # This proof remains valid but is no longer the supplied translation.
        generated = self.invoke(GOOD, "emit")
        header, rest = generated.split("theorem user_check", 1)
        statement, proof = rest.split(":=", 1)
        changed = header + "theorem user_check" + statement + ":= rfl\n#print" + proof.split("#print", 1)[1]
        self.assertNotEqual(generated, changed)
        self.target.write_text(changed)
        subprocess.run(["lake", "env", "lean", "-EhasSorry", "-j1", self.target],
                       check=True, capture_output=True)
        self.assertIn("stale", self.invoke(GOOD, "replay", ok=False))

    def test_abstract_carriers(self):
        case = (CASES / "abstract.forms").read_text()
        report = self.invoke(case)
        for proof in ("common", "example", "layouts", "lists", "split", "coincide"):
            self.assertIn("user_" + proof, report)
        for bad in (case.replace("Represents represented", "Represents"),
                    case.replace("Represents represented", "Represents identical"),
                    case.replace("Different Layout", "Equal Layout")):
            self.assertNotEqual(case, bad)
            self.assertIn("error", self.invoke(bad, ok=False))

    def test_representation_boundary(self):
        for text in ("(use Small Number) (def leak ((B Small) (b B)) Number b)",
                     "(use Layout Number) (def leak ((b Layout)) Number b)",
                     "(use Small) (def tooLarge () Small Small)"):
            self.assertIn("error", self.invoke(text, ok=False, explicit=True))
        self.invoke("(use Small Number) (def supplied ((B Small) "
                    "(read (all ((b B)) Number)) (b B)) Number (read b))")

    def test_table_construction(self):
        case = (CASES / "cycle.forms").read_text()
        self.assertIn("user_distinct", self.invoke(case))
        for old, new, diagnostic in [
                ("(nextIndex n2)", "(nextIndex (nextIndex n2))", "Valid user_n3"),
                ("(choose b c d a)", "(choose b c d)", "Application type mismatch"),
                ("(up unary arg)", "(root constant)", "Application type mismatch"),
                ("(choose b c d a)", "(choose b d c a)", "Tactic `decide`"),
                ("(follow identity)) c", "(follow identity)) d", "Tactic `decide`")]:
            with self.subTest(change=new):
                self.assertIn(old, case)
                self.assertIn(diagnostic, self.invoke(case.replace(old, new), ok=False))

    def test_unvisited_cell(self):
        case = (CASES / "cycle.forms").read_text()
        changed = case.replace("choose b c d a", "choose b c d b")
        self.assertIn("user_third", self.invoke(changed))
        fourth = "(prove visit () (Equal Point (result cycle (after twice twice)) a) compute)\n"
        self.assertIn("user_visit", self.invoke(case + fourth))
        self.assertIn("Tactic `decide`", self.invoke(changed + fourth, ok=False))

    def test_convenience(self):
        simple = """(use Arrow Point Equal same after shift identity initial Code interpret)
(def follow ((a Arrow)) Arrow (after a shift))
(def expanded () (all ((a Arrow)) Arrow) (fn ((a Arrow)) (after a shift)))
(prove sameImage ((a Arrow) (p Code))
  (Equal Code (interpret (follow a) p) (interpret (expanded a) p))
  (same Code (interpret (follow a) p)))
"""
        out = self.invoke(simple)
        self.assertIn("user_sameImage", out)
        self.assertNotIn("warning:", out)

    def test_function_assignment(self):
        case = (CASES / "assignment/five.forms").read_text()
        self.assertIn("user_every", self.invoke(case, explicit=True))

    def test_assignment_intent(self):
        case = (CASES / "assignment/five.forms").read_text()
        for before, after, claim in [
                ("(secondArg dst) (firstArg dst)", "(firstArg dst) (secondArg dst)", "exactImage"),
                ("(leftPoint n p) (rightPoint n p)", "(rightPoint n p) (leftPoint n p)", "every")]:
            with self.subTest(claim=claim):
                changed = case.replace(before, after, 1)
                diagonal, tail = changed.split("(prove oriented")
                self.assertIn("user_diagonal", self.invoke(diagonal))
                self.assertIn("Tactic `decide`", self.invoke(changed, ok=False))
                # Check the stronger contract separately, without the distinguishing sample.
                obligations = diagonal + "(use lookupAt" + tail.split("(use lookupAt")[1]
                self.assertIn("type mismatch", self.invoke(obligations, ok=False).lower())

    def test_four_constants(self):
        case = (CASES / "assignment/short.forms").read_text()
        self.assertIn("user_distinct", self.invoke(case))

    def test_multiple_operations(self):
        case = (CASES / "assignment/two.forms").read_text()
        self.assertIn("user_below", self.invoke(case))
        duplicate = case.replace("named n oneInput", "named nilIndex oneInput")
        self.assertIn("Tactic `decide`", self.invoke(duplicate, ok=False))
        missing = case.replace("(assign n z rest (constantFunction n z b) fs)", "fs")
        self.assertIn("type mismatch", self.invoke(missing, ok=False).lower())


if __name__ == "__main__":
    unittest.main()
