"""CLI checks for shared interpretation paths and replay against edited files."""
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path("experiments/interpretations/sharing")
NAMES = ("source", "target", "routes", "models")
FLIP = "0:0:0:2:2:2:1:1:1"
FIXED = "0:0:0:1:1:1:2:2:2"
LEFT = ("forward", "move", "goal", "test", "flipBack:stopped", FLIP)
RIGHT = ("reverse", "move", "goal", "test", "fixedBack:stopped", FIXED)
THIRD = ("third", "move", "goal", "test", "alternate:stopped", FLIP)


def files(ext):
    return [ROOT / f"{name}.{ext}" for name in NAMES]


def invoke(paths, *args, ok=True):
    cmd = ["lake", "env", "lean", "--run", "scripts/Shared.lean", *paths, "--", *args]
    p = subprocess.run(cmd, text=True, capture_output=True)
    if p.returncode != (0 if ok else 1) or (not ok and p.stdout):
        raise AssertionError(f"{cmd}\n{p.stdout}\n{p.stderr}")
    return p.stdout if ok else p.stderr


class Shared(unittest.TestCase):
    def test_inline_reports(self):
        paths = files("rows") + [ROOT / "alternate.rows"]
        paths = self.change(paths, "models", "stop 0 0 0", "stop 0 1 2")
        source = invoke(paths, "inline", *LEFT, *RIGHT, *THIRD)
        proof = self.root / "Batch.lean"
        cmd = ["lake", "env", "lean", "-EhasSorry", "-j1", proof]
        proof.write_text(source)
        subprocess.run(cmd, check=True)
        # Only change the last client's proof reference. Its table agrees with the first.
        before, case = source.split("namespace Case2\n")
        self.assertIn('"spinBack", "alternate"', case)
        proof.write_text(before + "namespace Case2\n" +
                         case.replace('"spinBack", "alternate"', '"spinBack", "flipped"'))
        self.assertEqual(subprocess.run(cmd, capture_output=True).returncode, 1)
        proof.write_text(source)
        paths[3].write_bytes(files("rows")[3].read_bytes())
        stale = subprocess.run(cmd, text=True, capture_output=True)
        self.assertEqual(stale.returncode, 1)
        self.assertIn("string literal does not match", stale.stdout + stale.stderr)

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def change(self, paths, section, old, new):
        changed = list(paths)
        i = NAMES.index(section)
        text = paths[i].read_text()
        self.assertIn(old, text)
        changed[i] = self.root / paths[i].name
        changed[i].write_text(text.replace(old, new, 1))
        return changed

    def test_three_assignments(self):
        paths = files("rows") + [ROOT / "alternate.rows"]
        out = invoke(paths, "expect", *LEFT, *RIGHT, *THIRD)
        self.assertEqual([s.split()[-1] for s in out.splitlines()
                          if s.startswith("second send spinBack ")],
                         ["flipped", "flipped", "alternate"])
        stale = self.change(paths, "target", "reverse flipped", "reverse renamed")
        self.assertIn("unknown name flipped", invoke(stale, "expect", *RIGHT, ok=False))
        invoke(stale, "expect", *THIRD)
        renamed = self.change(stale, "target", "spinBack flipped", "spinBack renamed")
        out = invoke(renamed, "expect", *LEFT, *RIGHT, *THIRD)
        self.assertEqual(out.count("second send spinBack renamed"), 2)
        extra = self.change(paths, "source", "return step:x", "let unused start\nreturn step:x")
        out = invoke(extra, "expect", *LEFT, *RIGHT, *THIRD)
        self.assertEqual(out.count("term (let @zero(()) in @flip(#2))"), 2)

    def test_three_repairs(self):
        paths = files("rows") + [ROOT / "alternate.rows"]
        wrong = self.change(paths, "target", "return flip:a", "return fixed:a")
        for query in (LEFT, RIGHT, THIRD):
            self.assertIn("expected (let @zero(()) in (let @fixed",
                          invoke(wrong, "show", *query[:4], ok=False))
        fixed = self.change(wrong, "target", "spinBack flipped", "spinBack fixedBack")
        invoke(fixed, "expect", *LEFT[:4], *RIGHT[4:], *RIGHT)
        self.assertIn("expected (let @zero(()) in (let @fixed",
                      invoke(fixed, "show", *THIRD[:4], ok=False))
        repaired = self.root / "alternate.rows"
        repaired.write_text(paths[-1].read_text().replace("spinBack alternate", "spinBack fixedBack"))
        invoke(fixed[:-1] + [repaired], "expect", *LEFT[:4], *RIGHT[4:], *RIGHT,
               *THIRD[:4], *RIGHT[4:])
        table = self.change(paths, "models", "flip 0 2 1", "flip 0 1 2")
        invoke(table, "expect", *LEFT[:5], FIXED, *RIGHT, *THIRD[:5], FIXED)

    def test_both(self):
        for ext in ("paths", "rows"):
            out = invoke(files(ext), "expect", *LEFT, *RIGHT)
            for field in ("uses S M F T G", "uses S M B T G", "term @flip(#1)",
                          "term @fixed(#1)", "source undo point", "middle spinBack resting",
                          "middle twiceBack resting", "target flipBack stopped",
                          "target fixedBack stopped", "outputs " + FLIP, "outputs " + FIXED):
                self.assertIn(field, out)

    def test_changed_proof(self):
        for ext in ("paths", "rows"):
            edited = self.change(files(ext), "target", "spinBack flipped", "spinBack alternate")
            self.assertIn("forward move goal test: unexpected leaves",
                          invoke(edited, "expect", *RIGHT, *LEFT, ok=False))
            invoke(edited, "expect", *LEFT[:4], "alternate:stopped", FLIP, *RIGHT)

    def test_changed_suffix(self):
        paths = self.change(files("paths"), "target", "return flip:a", "return fixed:a")
        paths = self.change(paths, "target", "spinBack flipped", "spinBack fixedBack")
        self.assertIn("unexpected leaves", invoke(paths, "expect", *LEFT, ok=False))
        self.assertIn("unexpected outputs", invoke(paths, "expect", *LEFT[:4],
                                                   RIGHT[4], FLIP, ok=False))
        invoke(paths, "expect", *LEFT[:4], *RIGHT[4:], *RIGHT)

    def test_citations(self):
        paths = files("paths")
        changed = self.change(paths, "target", "reverse flipped", "reverse also")
        changed = self.change(changed, "target", "spinBack flipped", "spinBack also")
        out = invoke(changed, "expect", *LEFT, *RIGHT)
        self.assertIn("query forward move goal test", out)
        self.assertIn("second send spinBack also", out)
        self.assertIn("target flipBack stopped", out)
        changed = self.change(paths, "target", "spinBack flipped", "spinBack fixedBack")
        invoke(changed, "expect", *RIGHT, ok=False)

    def test_boundaries(self):
        for ext in ("paths", "rows"):
            changed = self.change(files(ext), "target", "op zero 0\n", "")
            changed = self.change(changed, "target", "image spin", "op zero 0\nimage spin")
            if ext == "paths":
                self.assertIn("operation in arrow", invoke(changed, "expect", *LEFT, ok=False))
            else:
                invoke(changed, "expect", *LEFT)

    def test_model(self):
        paths = files("paths")
        self.assertIn("unexpected outputs", invoke(paths, "expect", *LEFT[:3],
                                                   "simple", *LEFT[4:], ok=False))
        edited = self.change(paths, "models", "flip 0 2 1", "flip 0 1 2")
        self.assertIn("unexpected outputs", invoke(edited, "expect", *LEFT, ok=False))
        invoke(edited, "expect", *RIGHT)
        edited = self.change(paths, "models", "flip 0 2 1", "flip 0 0 0")
        self.assertIn("fails a target law", invoke(edited, "show", *RIGHT[:4], ok=False))
        edited = self.change(paths, "models", "model test T", "model test M")
        self.assertIn("expected model of T", invoke(edited, "show", *LEFT[:4], ok=False))
        edited = self.change(paths, "models", "flip 0 2 1", "spin 0 2 1")
        self.assertIn("flip", invoke(edited, "show", *LEFT[:4], ok=False))

    def test_selection(self):
        for i in range(4):
            args = list(LEFT[:4])
            args[i] = "missing"
            self.assertIn("missing", invoke(files("paths"), "show", *args, ok=False))
        for old, new, error in [("via forward F G", "via forward G F", "cannot follow"),
                                ("arrow F S M", "arrow F S S", "cannot follow"),
                                ("via reverse", "via forward", "duplicate name"),
                                ("via forward F", "via forward S", "expected arrow")]:
            edited = self.change(files("paths"), "routes", old, new)
            self.assertIn(error, invoke(edited, "show", *LEFT[:4], ok=False))
        edited = self.change(files("rows"), "routes", "tProof fProof", "tProof bProof")
        invoke(edited, "show", *LEFT[:4], ok=False)

    def test_replay(self):
        for ext in ("paths", "rows"):
            original = files(ext)
            # Edit a different model. The requests still hold but require fresh input evidence.
            paths = self.change(original, "models", "stop 0 0 0", "stop 0 1 2")
            proof = self.root / "Trial.lean"
            proof.write_text(invoke(paths, "emit", *LEFT, *RIGHT) + """
theorem both : Compared inputs Case0.selected Case1.selected Case0.answer Case1.answer :=
  Case0.replay.compare Case1.replay
theorem unequal : Case0.answer.cell 1 0 ≠ Case1.answer.cell 1 0 := by decide
""")
            cmd = ["lake", "env", "lean", "-EhasSorry", "-j1", proof]
            subprocess.run(cmd, check=True)
            paths[-1].write_text(original[-1].read_text())
            p = subprocess.run(cmd, capture_output=True, text=True)
            self.assertEqual(p.returncode, 1)
            self.assertIn("error:", p.stdout)
            invoke(paths, "expect", *LEFT, *RIGHT)


if __name__ == "__main__":
    unittest.main()
