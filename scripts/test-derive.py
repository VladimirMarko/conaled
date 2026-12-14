"""Public proof requests, failed repairs and kernel replay of edited files."""
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path("experiments/interpretations")
MAPS = (ROOT / "spin.maps").read_text()
PROOFS = (ROOT / "spin.proofs").read_text()


class Derive(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        self.maps = root / "spin.maps"
        self.script = root / "spin.proofs"
        self.maps.write_text(MAPS)
        self.script.write_text(PROOFS)

    def command(self, mode="check", label="goal", model="test", *extra, ok=True):
        cmd = ["lake", "env", "lean", "--run", "scripts/Derive.lean",
               self.maps, self.script, mode, label, model, *extra]
        p = subprocess.run(cmd, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
        if not ok:
            self.assertFalse(p.stdout)
        return (p.stdout if ok else p.stderr).strip()

    def replay(self, text, ok=True):
        path = self.maps.parent / "Replay.lean"
        path.write_text(text)
        p = subprocess.run(["lake", "env", "lean", "-EhasSorry", path],
                           capture_output=True, text=True)
        self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
        if not ok:
            self.assertIn("error:", p.stdout + p.stderr)

    def test_provenance(self):
        out = self.command()
        self.assertIn("undo point", out)
        self.assertIn("spinBack resting", out)
        self.assertIn("flipBack stopped", out)
        proof = self.command("emit")
        self.replay(proof)
        self.replay(proof.replace('"flipBack", "stopped"', '"alternate", "stopped"'), False)
        self.script.write_text(PROOFS.replace("send spinBack flipped", "send spinBack alternate"))
        self.assertEqual(self.command(), out.replace("flipBack", "alternate"))
        self.replay(proof, False)
        self.replay(self.command("emit"))

    def test_repair(self):
        old = self.command("emit")
        self.maps.write_text(MAPS.replace("spin:a", "back:a"))
        self.replay(old, False)
        report = self.command(ok=False)
        self.assertIn("first undo", report)
        self.assertIn("expected (let @seed(()) in (let @back(", report)
        self.assertIn("got (let @seed(()) in (let @spin(", report)
        for label in ["first point", "second spinBack", "second twiceBack", "second resting"]:
            self.assertIn(label + " ok", report)
        self.script.write_text(PROOFS.replace("send undo spinBack", "send undo twiceBack"))
        self.assertIn("fixedBack stopped", self.command())
        self.replay(self.command("emit"))

    def test_countermodel(self):
        self.maps.write_text(MAPS.replace("spin:a", "reset:a"))
        self.assertIn("first undo", self.command(ok=False))
        text = self.command("counter", "undo", "test", "1", "0")
        self.assertIn("(.counter 1 0 0 1)", text)
        self.replay(text)
        self.replay(text.replace("(.counter 1 0", "(.counter 0 0"), False)
        for label, x, msg in [("undo", "0", "agree"), ("goal", "1", "agree"),
                              ("undo", "3", "out of range")]:
            self.assertIn(msg, self.command("counter", label, "test", x, "0", ok=False))
        self.maps.write_text(self.maps.read_text().replace("stop 0 2 1", "stop 1 2 0"))
        self.assertIn("target laws", self.command("counter", "undo", "test", "1", "0", ok=False))

    def test_binding(self):
        out = self.command(label="exchanged")
        self.assertIn("@step(#1)", out)
        self.assertIn(" = #0", out)
        self.script.write_text(PROOFS.replace("let w start", "let x start"))
        self.assertIn("first undo", self.command(ok=False))
        self.script.write_text(PROOFS.replace("let w start", "let fresh start"))
        self.assertEqual(out, self.command(label="exchanged", model="simple"))

    def test_invalid_references(self):
        for old, new, msg in [
            ("law undo", "law cancel", "unknown name undo"),
            ("law spinBack", "law resting", "duplicate law"),
            ("send undo spinBack", "", "unknown name undo"),
            ("send twiceBack fixedBack", "", "unknown name twiceBack"),
            ("send point resting", "send undo resting", "duplicate name undo"),
            ("send point resting", "send none resting", "undeclared axiom"),
            ("reverse flipped flipBack", "reverse flipped later\nreverse later flipped",
             "unknown name later"),
            ("chain goal twice point", "chain goal point twice", "expected"),
        ]:
            with self.subTest(new=new):
                self.script.write_text(PROOFS.replace(old, new))
                self.assertIn(msg, self.command(ok=False))


if __name__ == "__main__":
    unittest.main()
