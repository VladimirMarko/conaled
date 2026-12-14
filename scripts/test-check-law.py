"""Exercise the law command and replay against the files actually read."""
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path("experiments/interpretations")
MAPS = ROOT / "turn.maps"
LAW = ROOT / "turn.laws"
EDIT = ROOT / "changed.laws"


def command(law=LAW, model="changed", mode="check", label="origin", maps=MAPS, ok=True):
    cmd = ["lake", "env", "lean", "--run", "scripts/CheckLaw.lean",
           maps, law, mode, label, model]
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != (0 if ok else 1) or (not ok and p.stdout):
        raise AssertionError(f"{cmd}\n{p.stdout}\n{p.stderr}")
    return (p.stdout if ok else p.stderr).strip()


class CheckLaw(unittest.TestCase):
    def test_results(self):
        self.assertEqual(command(), "valid")
        self.assertEqual(command(model="basic"), "counterexample x=0 v=0 left=2 right=0")
        self.assertEqual(command(EDIT), "counterexample x=0 v=1 left=1 right=0")


    def test_bad_input(self):
        self.assertIn("unknown law", command(label="missing", ok=False))
        self.assertIn("unknown name", command(model="other", ok=False))
        with tempfile.TemporaryDirectory() as folder:
            law = Path(folder) / "scope.laws"
            law.write_text(LAW.read_text().replace("return start", "return z"))
            self.assertIn("unknown operation or variable z", command(law, ok=False))
            law.write_text(LAW.read_text() + "return v\n")
            self.assertIn("unexpected rows", command(law, ok=False))

    def test_replay(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)
            maps = path / "input.maps"
            law = path / "input.laws"
            maps.write_text(MAPS.read_text())
            law.write_text(LAW.read_text())

            def replay(text, ok):
                file = path / "Replay.lean"
                file.write_text(text)
                p = subprocess.run(["lake", "env", "lean", "-EhasSorry", file],
                                   capture_output=True, text=True)
                self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
                if not ok:
                    self.assertIn("error:", p.stdout + p.stderr)

            proof = command(law, mode="emit", maps=maps)
            self.assertIn('"origin" "changed" .valid', proof)
            replay(proof, True)
            law.write_text(LAW.read_text().replace("turn:z:z", "start"))
            self.assertEqual(command(law), "valid")
            replay(proof, False)
            law.write_text(LAW.read_text())
            maps.write_text(MAPS.read_text().replace("mix:b:a", "mix:a:b"))
            self.assertEqual(command(law, maps=maps), "valid")
            replay(proof, False)
            witness = command(EDIT, mode="emit")
            self.assertIn("(.counter 0 1 1 0)", witness)
            replay(witness, True)
            replay(witness.replace(".counter 0 1 1 0", ".counter 0 0 1 0"), False)


if __name__ == "__main__":
    unittest.main()
