"""Run in the standalone support directory."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
SOURCE = """(use Small Equal symmetry)
(omit turn symmetry guess guess guess proof)
(prove reverse ((A Small) (x A) (y A) (law (Equal A x y)))
  (Equal A y x)
  (via turn (proof law)))
"""
DRAFT = """(use Small Equal symmetry)
(prove reverse ((A Small) (x A) (y A) (law (Equal A x y))) (Equal A y x) (symmetry guess guess guess law))
"""


class Calls(unittest.TestCase):
    def cli(self, src, *args, status=0):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "input"
            path.write_text(src)
            run = subprocess.run([sys.executable, HERE / "omit.py", path, *args],
                                 text=True, capture_output=True)
            self.assertEqual(run.returncode, status, run.stderr)
            return run.stdout if status == 0 else run.stderr


    def test_named_reverse(self):
        self.assertEqual(self.cli(SOURCE), DRAFT)


    def test_reject_another_witness_before_inference(self):
        params = "(law (Equal A x y))"
        both = params + " (other (Equal A x y))"
        with tempfile.TemporaryDirectory() as tmp:
            corrupt = Path(tmp) / "candidate"
            corrupt.write_text(DRAFT.replace(params, both).replace("guess law", "guess other"))
            err = self.cli(SOURCE.replace(params, both), "--check", corrupt, status=1)
            self.assertIn("5:3", err)
            self.assertIn("turn argument 4", err)
            self.assertIn("other", err)
            self.assertIn("law", err)

    def test_labels_must_match_the_declared_order(self):
        err = self.cli(SOURCE.replace("(proof law)", "(proof law) (proof law)"), status=1)
        self.assertIn("5:3 turn expected roles proof", err)

    def test_unknown_target_cannot_capture_a_parameter(self):
        bad = SOURCE.replace("turn symmetry", "turn localLaw").replace(
            "(law (Equal", "(localLaw (all ((u A)) A)) (law (Equal")
        err = self.cli(bad, status=1)
        self.assertIn("2:1 unknown global localLaw", err)

    def test_reject_duplicate_pattern(self):
        more = SOURCE.splitlines()[1]
        self.assertIn("duplicate pattern turn", self.cli(SOURCE + more, status=1))

    def test_missing_role_reports_the_location(self):
        bad = SOURCE.replace("(proof law)", "")
        self.assertIn("5:3 turn expected roles proof", self.cli(bad, status=1))

    def test_ordered_positionals_produce_same_draft(self):
        self.assertEqual(self.cli(SOURCE.replace("via turn (proof law)", "pos turn law")), DRAFT)

    def test_duplicate_role_rejected_even_when_values_agree(self):
        bad = SOURCE.replace("guess proof)", "proof proof)").replace("(proof law)", "(proof law) (proof law)")
        self.assertIn("duplicate role proof", self.cli(bad, status=1))

    def test_role_cannot_turn_into_an_omission(self):
        self.assertIn("turn argument 4", self.cli(SOURCE.replace("proof law", "proof guess"), status=1))

    def test_missing_pattern_diagnostic(self):
        err = self.cli(SOURCE.replace("via turn", "via absent"), status=1)
        self.assertIn("5:3 unknown pattern absent", err)

    def test_binding_an_existing_global_changes_ownership(self):
        bad = SOURCE.replace("(law (Equal", "(symmetry A) (law (Equal")
        self.assertIn("duplicate name symmetry", self.cli(bad, status=1))

    def test_bad_vector_has_declaration_position(self):
        bad = SOURCE.replace("guess proof)", "guess (proof A))")
        self.assertIn("2:1 malformed pattern", self.cli(bad, status=1))

    def test_expansion_to_ordinary_witness(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "selected"
            self.cli(SOURCE, "--offer", target)
            self.assertEqual((target / "expanded.forms").read_text(),
                             DRAFT.replace("guess guess guess", "A x y"))

    def test_reference_change(self):
        params = "(law (Equal A x y))"
        both = params + " (other (Equal A x y))"
        with tempfile.TemporaryDirectory() as tmp:
            expected = Path(tmp) / "expected"
            expected.write_text(DRAFT.replace(params, both).replace("guess guess guess law", "A x y other"))
            err = self.cli(SOURCE.replace(params, both), "--offer", Path(tmp) / "out",
                           "--reference", expected, status=1)
            self.assertIn("5:3 turn argument 4", err)
            self.assertIn("selected law", err)
            self.assertIn("restore other", err)

    def test_regrouped_reference(self):
        params = "(law (Equal A x y))"
        both = params + " (other (Equal A x y))"
        with tempfile.TemporaryDirectory() as tmp:
            expected = Path(tmp) / "expected"
            expected.write_text(DRAFT.replace(params, both).replace("symmetry guess guess guess law", "(symmetry A x y) other"))
            err = self.cli(SOURCE.replace(params, both), "--offer", Path(tmp) / "out",
                           "--reference", expected, status=1)
            self.assertIn("5:3 turn argument 4", err)
            self.assertNotIn("argument 1", err)
            self.assertIn("restore other", err)

    def test_bad_order(self):
        form = SOURCE.replace("guess proof)", "end proof)").replace("turn (proof law)", "turn (proof law) (end y)")
        self.assertIn("5:3 turn expected roles end proof", self.cli(form, status=1))

    def test_exclude_statements(self):
        src = SOURCE.replace("(use Small Equal symmetry)", "(use Small Equal symmetry)\n(omit eq Equal type first next)")
        src = src.replace("(Equal A y x)", "(pos eq A y x)")
        with tempfile.TemporaryDirectory() as tmp:
            candidate = Path(tmp) / "draft"
            candidate.write_text(DRAFT)
            self.assertIn("outside proof", self.cli(src, "--check", candidate, status=1))

    def test_unresolved(self):
        bad = SOURCE.replace("guess proof)", "guess guess)").replace("turn (proof law)", "turn")
        with tempfile.TemporaryDirectory() as tmp:
            err = self.cli(bad, "--offer", Path(tmp) / "out", status=1)
            self.assertIn("unresolved", err)
            self.assertIn("5:3 turn argument 4", err)

    def test_wrong_type(self):
        bad = SOURCE.replace("proof law", "proof x")
        with tempfile.TemporaryDirectory() as tmp:
            err = self.cli(bad, "--offer", Path(tmp) / "out", status=1)
            self.assertIn("type error", err)
            self.assertNotIn("unresolved", err)

    def test_unprintable(self):
        src = """(use Small Equal same)
(omit refl same guess guess)
(prove onIdentity ((A Small))
  (Equal (all ((v A)) A) (fn ((x A)) x) (fn ((y A)) y))
  (pos refl))
"""
        with tempfile.TemporaryDirectory() as tmp:
            err = self.cli(src, "--offer", Path(tmp) / "out", status=1)
            self.assertIn("ordinary syntax", err)

    def test_preserve_binding_types(self):
        src = """(use Small Equal)
(omit eq Equal type first next)
(prove keep ((A Small) (x A)) (all ((p (Equal A x x))) (Equal A x x))
  (fn ((p (pos eq A x x))) p))
"""
        with tempfile.TemporaryDirectory() as tmp:
            candidate = Path(tmp) / "draft"
            candidate.write_text(src.replace("(omit eq Equal type first next)", "")
                                 .replace("pos eq", "Equal"))
            self.assertIn("binder", self.cli(src, "--check", candidate, status=1))

    def test_malformed_entry(self):
        for raw in ("()", "(use (bad))", "(prove (bad) () a b)"):
            err = self.cli(raw, status=1)
            self.assertNotIn("Traceback", err)
            self.assertIn("1:1", err)

    def test_grouping_is_not_a_repair(self):
        params = "(x A) (y A) (law (Equal A x y))"
        both = "(f (all ((a A) (b A)) A)) (x A) (y A) (law (Equal A (f x y) y)) (other (Equal A (f x y) y))"
        def mapped(src):
            return src.replace(params, both).replace("(Equal A y x)", "(Equal A y (f x y))")
        with tempfile.TemporaryDirectory() as tmp:
            expected = Path(tmp) / "expected"
            expected.write_text(mapped(DRAFT).replace("guess guess guess law", "A (f x y) y other"))
            err = self.cli(mapped(SOURCE), "--offer", Path(tmp) / "out", "--reference", expected, status=1)
            self.assertIn("selected law", err)
            self.assertNotIn("argument 2", err)

    def test_reserved_operator(self):
        src = SOURCE.replace("(use Small", "(use via Small")
        self.assertIn("reserved via", self.cli(src, status=1))

if __name__ == "__main__":
    unittest.main()
