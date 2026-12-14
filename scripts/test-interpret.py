"""Check the translation command and replay its output against edited files."""
from pathlib import Path
import subprocess
import tempfile
import unittest


SOURCE = Path("experiments/interpretations/turn.maps")


def command(path, *args, ok=True):
    cmd = ["lake", "env", "lean", "--run", "scripts/Interpret.lean", path, *args]
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != (0 if ok else 1) or (not ok and p.stdout):
        raise AssertionError(f"{cmd}\n{p.stdout}\n{p.stderr}")
    return p.stdout if ok else p.stderr


class Interpret(unittest.TestCase):
    def test_retarget(self):
        for model, answer in [("basic", 3), ("changed", 1)]:
            text = command(SOURCE, "run", "move", model, "0", "1")
            self.assertIn("@diff", text)
            self.assertIn("@shift", text)
            self.assertIn(f"result {answer}", text)

    def test_scope(self):
        edits = [
            ("image turn a b", "image turn a", "wrong parameter count"),
            ("image turn a b", "image turn a a", "duplicate parameter"),
            ("image start", "image turn", "expected image start"),
            ("image seed\nreturn zero\n", "", "expected image seed"),
            ("return seed", "return x", "unknown operation or variable x"),
            ("return zero", "return t", "unknown operation or variable t"),
            ("return mix:b:a", "return mix:b", "wrong arity"),
        ]
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "test.maps"
            for before, after, reason in edits:
                with self.subTest(before=before, after=after):
                    path.write_text(SOURCE.read_text().replace(before, after))
                    error = command(path, "run", "move", "basic", "0", "1", ok=False)
                    self.assertIn(reason, error)

    def test_request(self):
        for args, reason in [
            (("gone", "basic", "0", "1"), "unknown program"),
            (("move", "absent", "0", "1"), "unknown name"),
            (("move", "basic", "0", "4"), "outside carrier"),
        ]:
            self.assertIn(reason, command(SOURCE, "run", *args, ok=False))

    def test_source_change(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "turn.maps"
            path.write_text(SOURCE.read_text().replace("turn:x:v", "turn:v:x"))
            self.assertIn("result 1", command(path, "run", "move", "basic", "0", "1"))

    def test_replay(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "turn.maps"
            path.write_text(SOURCE.read_text())
            proof = command(path, "emit", "move", "basic", "0", "0")
            self.assertIn('Verified source tokens ⟨"move", "basic", 0, 0⟩', proof)

            def replay(text, ok):
                file = path.with_suffix(".lean")
                file.write_text(text)
                p = subprocess.run(["lake", "env", "lean", "-EhasSorry", file],
                                   capture_output=True, text=True)
                self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
                if not ok:
                    self.assertIn("error:", p.stdout + p.stderr)

            replay(proof, True)
            replay(proof.replace("shift(#0)", "shift(#1)"), False)
            path.write_text(SOURCE.read_text().replace("mix:b:a", "mix:a:b"))
            self.assertIn("result 2", command(path, "run", "move", "basic", "0", "0"))
            self.assertIn("result 1", command(path, "run", "move", "basic", "0", "1"))
            replay(proof, False)
            replay(command(path, "emit", "move", "basic", "0", "1"), True)


if __name__ == "__main__":
    unittest.main()
