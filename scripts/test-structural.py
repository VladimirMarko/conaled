"""Check explicit structural proof routes, edits and kernel replay."""
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path("experiments/interpretations")


class Structural(unittest.TestCase):
    def setUp(self):
        out = tempfile.TemporaryDirectory()
        self.addCleanup(out.cleanup)
        self.root = Path(out.name)
        self.maps = self.root / "maps"
        self.script = self.root / "proofs"
        self.source = (ROOT / "turn.maps").read_text()
        self.plan = (ROOT / "turn.plan").read_text()
        self.explicit = (ROOT / "turn.proofs").read_text()
        self.maps.write_text(self.source)

    def run_cli(self, *args, ok=True):
        p = subprocess.run(["lake", "env", "lean", "--run", "scripts/Derive.lean", *args],
                           text=True, capture_output=True)
        self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
        if not ok:
            self.assertFalse(p.stdout)
        return p.stdout if ok else p.stderr

    def expand(self, source, fuel="8", ok=True):
        self.script.write_text(source)
        return self.run_cli("expand", self.maps, self.script, fuel, ok=ok)

    def replay(self, proof, ok=True):
        path = self.root / "Replay.lean"
        path.write_text(proof)
        p = subprocess.run(["lake", "env", "lean", "-EhasSorry", "-j1", path],
                           capture_output=True, text=True)
        self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
        if not ok:
            self.assertIn("error", p.stdout + p.stderr)

    def ask(self, mode="check", model="changed", *args, ok=True):
        return self.run_cli(self.maps, self.script, mode, "goal", model, *args, ok=ok)

    def test_expand(self):
        self.assertEqual(self.expand(self.plan), self.explicit)
        self.assertIn("more steps", self.expand(self.plan, "6", ok=False))
        self.assertIn("expected", self.expand(self.plan.replace(
            "derive back undoMix", "derive back recover"), ok=False))
        self.script.write_text(self.explicit)
        goal = self.ask()
        self.assertIn("source undo origin", goal)
        self.assertIn("middle back base", goal)
        self.assertIn("target recover fixed", goal)
        proof = self.ask("emit")
        self.replay(proof)
        # Contract the right projection first. Same leaves, different proof and input.
        self.script.write_text(self.explicit.replace("b pls prf", "b prf pls", 1))
        self.assertEqual(self.ask(), goal)
        self.replay(proof, False)
        self.replay(self.ask("emit"))

    def test_boundaries(self):
        for old, new in [("let w turn:x:v\nreturn turn:w:v", "let v turn:x:v\nreturn turn:v:v"),
                         ("let z mix:v:x\nreturn mix:v:z", "let z mix:v:v\nreturn mix:z:x")]:
            with self.subTest(edit=new):
                self.assertIn("expected", self.expand(self.plan.replace(old, new), ok=False))
        self.assertIn("expected", self.expand(self.plan.replace(
            "derive undo back", "send undo back"), ok=False))
        self.script.write_text(self.explicit.replace("pls", "plf", 1))
        self.assertIn("cannot contract", self.ask(ok=False))
        self.script.write_text(self.explicit)
        self.assertIn("target laws", self.ask(model="basic", ok=False))
        self.maps.write_text(self.source.replace("mix:b:a", "mix:a:b"))
        self.assertIn("expected", self.expand(self.plan, ok=False))
        self.script.write_text(self.explicit)
        self.assertIn("counter", self.ask("counter", "changed", "0", "1"))

    def test_weak(self):
        self.script.write_text((ROOT / "weak.proofs").read_text())
        self.assertIn("unknown name base", self.ask(model="basic", ok=False))
        refutation = self.ask("counter", "basic", "0", "0")
        self.assertIn("(.counter 0 0 2 0)", refutation)
        self.replay(refutation)

    def test_addition(self):
        self.maps.write_text((ROOT / "plus.maps").read_text())
        source = self.expand((ROOT / "plus.plan").read_text())
        self.script.write_text(source)
        self.assertIn("target evenLeft", self.run_cli(
            self.maps, self.script, "check", "zeroRight", "union"))
        self.replay(self.run_cli(self.maps, self.script, "emit", "zeroRight", "bits"))


if __name__ == "__main__":
    unittest.main()
