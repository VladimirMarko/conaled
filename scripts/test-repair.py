"""Black-box regressions for local repair and full shared replay."""
from pathlib import Path
import subprocess
import tempfile
import unittest

SHARING = Path("experiments/interpretations/sharing")
REPAIR = Path(__file__).with_name("Repair.lean")


class Repair(unittest.TestCase):
    def setUp(self):
        out = tempfile.TemporaryDirectory()
        self.addCleanup(out.cleanup)
        self.root = Path(out.name)
        self.original = "".join((SHARING / f"{part}.rows").read_text()
                                for part in ["source", "routes", "target", "models", "alternate"])
        self.base = self.root / "before.rows"
        self.base.write_text(self.original)

    def command(self, edited, mode="repair", ok=True, paths=("forward", "reverse")):
        draft = self.root / "edited.rows"
        draft.write_text(edited)
        args = [arg for p in paths for arg in (p, "move", "goal", "test")]
        run = subprocess.run(["lake", "env", "lean", "--run", REPAIR,
                              mode, self.base, draft, "8", *args], text=True, capture_output=True)
        self.assertEqual(run.returncode, 0 if ok else 1, run.stderr + run.stdout)
        if not ok:
            self.assertFalse(run.stdout)
        self.assertEqual(draft.read_text(), edited)
        return run.stdout, run.stderr

    def test_rename_preserves_reversal(self):
        edit = self.original.replace("law fixedBack", "law fixedAgain")
        out, report = self.command(edit)
        self.assertEqual(out, edit.replace(
            "send twiceBack fixedBack", "send twiceBack fixedAgain", 1))
        self.assertIn("forward move goal test ok", report)
        self.assertIn("reverse move goal test ok", report)
        self.assertIn("fixedBack stopped -> fixedAgain stopped", report)

    def test_unselected_assignment_and_clients(self):
        edit = self.original.replace("law fixedBack", "law fixedAgain")
        _, error = self.command(edit, ok=False, paths=("forward", "third", "reverse"))
        self.assertIn("forward move goal test ok", error)
        self.assertIn("reverse move goal test ok", error)
        self.assertIn("third move goal test failed", error)
        self.assertIn("unknown name fixedBack", error)
        _, error = self.command(edit, "check", ok=False, paths=("forward",))
        self.assertIn("forward move goal test failed", error)

    def test_change_image_and_regenerate(self):
        edited = self.original.replace("return spin:a", "return back:a")
        answer, report = self.command(edited)
        self.assertIn("send undo twiceBack", answer)
        self.assertIn("send spinBack flipped", answer)
        self.assertIn("- send undo spinBack", report)
        self.assertIn("+ send undo twiceBack", report)
        self.assertIn("middle spinBack resting -> twiceBack resting", report)
        self.assertIn("outputs changed", report)
        regenerated, full = self.command(edited, "regenerate")
        self.assertIn("send spinBack alternate", regenerated)
        self.assertIn("second spinBack flipBack -> alternate", full)
        explicit, checked = self.command(answer, "check")
        self.assertEqual(explicit, answer)
        self.assertIn("first undo spinBack -> twiceBack", checked)
        self.assertIn("second spinBack flipBack -> flipBack", checked)

    def test_avoid_capture_across_clients_and_resets(self):
        original = self.original.replace("alternate", "auto0")
        start = original.index("law auto0")
        draft = (original[:start] + original[original.index("law fixedBack"):]).replace(
            "reverse flipped flipBack\n", "")
        self.base.write_text(original)
        _, report = self.command(draft, ok=False, paths=("forward", "third"))
        self.assertIn("reserved auto0", report)
        self.assertIn("+ reverse auto1 flipBack", report)
        self.assertIn("third move goal test failed", report)
        self.assertIn("unknown name auto0", report)
        for mode in ("repair", "regenerate"):
            with self.subTest(mode=mode):
                self.base.write_text(original.replace("send spinBack flipped", "send spinBack auto0"))
                out, report = self.command(
                    draft.replace("send spinBack flipped", "send spinBack auto0"), mode)
                self.assertIn("reserved auto0", report)
                self.assertIn("reverse auto1 flipBack", out)
                self.assertIn("send spinBack auto1", out)
                self.assertNotIn("reverse auto0", out)

    def test_shared_image(self):
        edit = self.original.replace("return flip:a", "return fixed:a")
        out, report = self.command(edit)
        self.assertEqual(out, edit.replace("send spinBack flipped", "send spinBack fixedBack"))
        self.assertIn("target flipBack stopped -> fixedBack stopped", report)
        self.assertIn("target fixedBack stopped -> fixedBack stopped", report)

    def test_helper_conflicts_and_scope(self):
        edit = self.original.replace("reverse flipped flipBack", "reverse auto0 stopped")
        start = edit.index("law alternate")
        edit = edit[:start] + edit[edit.index("law fixedBack"):]
        out, report = self.command(edit)
        self.assertIn("reverse auto0 stopped", out)
        self.assertIn("reverse auto1 flipBack", out)
        self.assertIn("send spinBack auto1", out)
        self.assertIn("reserved auto0", report)
        self.assertIn("+ reverse auto1 flipBack", report)
        self.assertNotIn("+ send resting stopped", report)
        conflict = out.replace("reverse auto1", "reverse auto0")
        _, error = self.command(conflict, ok=False)
        self.assertIn("auto0", error)

    def test_shared_premise_and_alternative(self):
        both = self.original.replace("law stopped", "law anchored")
        _, report = self.command(both)
        self.assertIn("flipBack stopped -> flipBack anchored", report)
        self.assertIn("fixedBack stopped -> fixedBack anchored", report)
        other = self.original.replace("law alternate", "law spare")
        out, report = self.command(other)
        self.assertIn("send spinBack flipped", out)
        self.assertIn("target flipBack stopped -> flipBack stopped", report)
        self.assertIn("target fixedBack stopped -> fixedBack stopped", report)
        self.assertIn("+ law spare", report)

    def test_no_search_proof_and_stale_baseline(self):
        absent = self.original.replace("law fixedBack", "law fixedAgain").replace(
            "let z fixed:x\nreturn fixed:z", "let z flip:x\nreturn flip:z")
        _, error = self.command(absent, ok=False)
        self.assertIn("no proposal for twiceBack within search bounds", error)
        self.assertIn("forward move goal test failed", error)
        self.assertIn("reverse move goal test failed", error)
        self.base.write_text(self.original.replace("send resting stopped", "send resting gone"))
        _, error = self.command(self.original, ok=False)
        self.assertIn("baseline", error)
        self.assertIn("unknown name gone", error)

    def test_preserve_bytes_and_ignore_unselected_helper_assignment(self):
        changed = self.original.replace("send spinBack flipped", " send  spinBack flipped  ")
        draft = changed.replace("law fixedBack", "law fixedAgain")
        out, _ = self.command(draft)
        self.assertEqual(out, draft.replace("send twiceBack fixedBack",
                                            "send twiceBack fixedAgain", 1))
        checked, _ = self.command(changed.rstrip(), "check")
        self.assertEqual(checked, changed.rstrip())


if __name__ == "__main__":
    unittest.main()
