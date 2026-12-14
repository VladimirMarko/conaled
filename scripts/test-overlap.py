"""Exercise expansion, changed cells and replay of claims tied to both inputs."""
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path("experiments/theory-files")
SOURCE = ROOT / "paths.groups"
DIRECT = ROOT / "paths.relations"


# Exercise the direct edge even when the attached program ran on another sample.
DENIED = """
open SquareKit.FiniteTheory.Comparison in
theorem denied : ∃ q, request matrix "feed" "clear" ⟨0,0,0,0⟩ = .ok q ∧
    ∃ (x : Value q.left.n) (y : Value q.right.n),
      x.val = 1 ∧ y.val = 3 ∧ ¬ q.path.relates x y := by
  obtain ⟨q,e,x,y,h,k,r⟩ := replay.permission
  exact ⟨q,e,x,y,h,k,fun a => Status.noConfusion (r.mp a)⟩
"""
PERMITTED = """
open SquareKit.FiniteTheory.Comparison in
theorem permitted : ∃ q, request matrix "feed" "clear" ⟨0,0,0,0⟩ = .ok q ∧
    ∃ (x : Value q.left.n) (y : Value q.right.n),
      x.val = 2 ∧ y.val = 3 ∧ q.path.relates x y := by
  obtain ⟨q,e,x,y,h,k,r⟩ := replay.permission
  exact ⟨q,e,x,y,h,k,r.mpr rfl⟩
"""


def invoke(src, *args, ok=True):
    p = subprocess.run(["lake", "env", "lean", "--run", "scripts/Overlap.lean", src, *args],
                       text=True, capture_output=True)
    if p.returncode != (0 if ok else 1) or (not ok and p.stdout):
        raise AssertionError(f"{p.args}\n{p.stdout}\n{p.stderr}")
    return p.stdout if ok else p.stderr


class Overlap(unittest.TestCase):
    def test_grid(self):
        text = invoke(SOURCE, "expand", "negative")
        self.assertEqual(text.split(), DIRECT.read_text().split())

    def test_edits(self):
        with tempfile.TemporaryDirectory() as folder:
            other = Path(folder) / "edited"
            before = "direct bit shade a b / a a:b a:b b"
            cases = [
                ("direct bit shade a a:b / a a:b a:b b", ["direct + 1 0"]),
                ("direct bit shade a b / a a:b a b", ["direct - 1 2"]),
                ("direct bit shade a b / a a:b:c a:b b", []),
                ("direct bit shade a:c b / a:c a:b:c a:b b", []),
                ("direct bit shade a - / a a:b a:b b",
                 ["direct - 1 1", "direct - 1 2", "direct - 1 3"]),
            ]
            for after, edits in cases:
                with self.subTest(after=after):
                    other.write_text(SOURCE.read_text().replace(before, after))
                    diff = invoke(SOURCE, "diff", other, "negative")
                    self.assertEqual(diff.strip().splitlines(), edits)

    def test_malformed(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "bad"
            for new, reason in [
                ("a b / a", "expected 6 entries"),
                ("a b c / a b", "2 left and 3 right"),
                ("a b / a bad-name b", "expected identifier, got bad-name"),
                ("a b a a:b b", "expected one /"),
            ]:
                path.write_text(SOURCE.read_text().replace("a b / a a:b b", new))
                self.assertIn(reason, invoke(path, "expand", "negative", ok=False))

    def test_replay(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)
            source = path / "trial.groups"
            matrix = path / "trial.relations"
            source.write_text(SOURCE.read_text())
            matrix.write_text(DIRECT.read_text())

            def emit(right, ok=True):
                return invoke(source, "emit", matrix, "path", "negative",
                              "0", "0", right, "1", ok=ok)

            def replay(text, ok):
                proof = path / "Proof.lean"
                proof.write_text(text)
                p = subprocess.run(["lake", "env", "lean", "-EhasSorry", proof],
                                   text=True, capture_output=True)
                self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
                if not ok:
                    self.assertIn("error:", p.stdout + p.stderr)

            proof = emit("1")
            self.assertIn("(.success 1 2)", proof)
            replay(proof, True)
            self.assertIn(".blocked", emit("0"))
            self.assertIn(".absent", emit("3"))
            source.write_text(SOURCE.read_text().replace(
                "a b / a a:b b", "a:c b / a:c a:b:c b"))
            self.assertEqual(invoke(source, "expand", "negative").split(),
                             DIRECT.read_text().split())
            replay(proof, False)
            source.write_text(SOURCE.read_text())
            matrix.write_text(DIRECT.read_text().replace(
                "strict bit shade 1 1 1 0", "strict bit shade 1 1 0 0"))
            self.assertIn("matrix differs", emit("1", ok=False))
            replay(proof, False)
            matrix.write_text(DIRECT.read_text().replace("limit 0 3 3", "limit 3 3 3"))
            self.assertIn("matrix differs", emit("0", ok=False))

    def test_groups_as_operation(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder) / "collision"
            source.write_text(
                "op groups 2\nmodels\nmodel L 2\nlimit 2 2\ngroups 1 1 0 0\n"
                "groups near L L a b / a b\nprogram go\nreturn groups:v:v\n")
            text = invoke(source, "expand", "go")
            self.assertIn("groups 1 1 0 0", text)
            self.assertIn("relate near L L 1 0 0 1", text)

    def test_expected_outcome(self):
        request = ("expect", DIRECT, "path", "negative", "0", "0", "1", "1")
        self.assertIn("(.success 1 2)", invoke(SOURCE, *request, "success", "1", "2"))
        for wrong in [("success", "1", "0"), ("absent",)]:
            self.assertIn("expected claim failed", invoke(SOURCE, *request, *wrong, ok=False))

    def test_exception(self):
        normal = ROOT / "studio.groups"
        excluded = ROOT / "except.groups"
        grid = ROOT / "studio.relations"
        cut = ROOT / "except.relations"
        self.assertEqual(excluded.read_text(), "veto feed 1 3\n" + normal.read_text())
        self.assertEqual([(i, a, b) for i, (a, b) in enumerate(zip(
            grid.read_text().split(), cut.read_text().split(), strict=True)) if a != b],
            [(grid.read_text().split().index("relate") + 4 + 1 * 5 + 3, "1", "0")])

        def request(src, matrix, label, tag, *claim, ok=True):
            return invoke(src, "witness", matrix, "feed", "1", "3", label, tag,
                          "feed", "clear", "1", "1", "3", "3", *claim, ok=ok)

        for label in ("day", "night"):
            proof = request(normal, grid, label, "allowed", "success", "0", "0")
            self.assertIn("Evidence src matrix", proof)
            self.assertIn(".absent", request(excluded, cut, label, "suppressed", "absent"))
        self.assertIn("expected claim failed", request(
            excluded, cut, "day", "suppressed", "success", "0", "0", ok=False))
        self.assertIn("matrix differs", request(
            excluded, grid, "night", "suppressed", "absent", ok=False))
        for label, state in [("day", "allowed"), ("late", "suppressed")]:
            self.assertIn("incorrect reason", request(
                excluded, cut, label, state, "absent", ok=False))
        with tempfile.TemporaryDirectory() as folder:
            src = Path(folder) / "edited"
            for header, problem in [
                ("veto feed 3 3", "out of range"),
                ("veto feed 1 5", "out of range"),
                ("veto feed 1", "expected veto"),
                ("veto unknown 1 3", "edited group"),
                ("veto feed 1 3\nveto feed 1 3", "duplicate veto"),
            ]:
                src.write_text(header + "\n" + normal.read_text())
                self.assertIn(problem, request(src, cut, "day", "suppressed", "absent", ok=False))

            # The pair (0,4) already has no shared shift.
            src.write_text("veto feed 0 4\n" + normal.read_text())
            self.assertIn(".success", request(src, grid, "day", "allowed", "success", "0", "0"))
            src.write_text(excluded.read_text())
            proof = Path(folder) / "Proof.lean"
            other = invoke(src, "witness", cut, "feed", "2", "3", "night", "allowed",
                           "feed", "clear", "1", "2", "4", "1", "success", "0", "0")
            proof.write_text(other + PERMITTED)
            subprocess.run(["lake", "env", "lean", "-EhasSorry", proof], check=True)
            proof.write_text(request(src, cut, "day", "suppressed", "absent") + DENIED)
            for name, code in [("day", 0), ("morning", 1)]:
                src.write_text(excluded.read_text().replace("day", name))
                p = subprocess.run(["lake", "env", "lean", "-EhasSorry", proof],
                                   text=True, capture_output=True)
                self.assertEqual(p.returncode, code, p.stdout + p.stderr)
                if code:
                    self.assertIn("error:", p.stdout + p.stderr)

    def test_composed_exception(self):
        with tempfile.TemporaryDirectory() as folder:
            src = Path(folder) / "edited"
            cut = Path(folder) / "grid"
            groups = SOURCE.read_text().replace("a b / a a:b b", "a:h b:c / a:h a:c b")
            src.write_text(groups)
            base = ("blur", "0", "0", "h")
            claim = ("path", "negative", "1", "1", "3", "3")
            self.assertIn(".success", invoke(src, "witness", DIRECT, *base, "allowed",
                                             *claim, "success", "0", "0"))
            self.assertIn(".blocked", invoke(src, "witness", DIRECT, *base, "allowed",
                                             "path", "negative", "0", "0", "0", "1", "blocked"))
            src.write_text("veto blur 0 0\n" + groups)
            cut.write_text(DIRECT.read_text().replace("blur bit tone 1 1", "blur bit tone 0 1"))
            args = ("witness", cut, *base, "suppressed")
            self.assertIn(".counter", invoke(src, *args, *claim, "counter", "0", "0"))
            self.assertIn("expected claim failed", invoke(
                src, *args, *claim, "success", "0", "0", ok=False))
            self.assertIn(".absent", invoke(
                src, *args, "path", "negative", "0", "0", "0", "1", "absent"))


if __name__ == "__main__":
    unittest.main()
