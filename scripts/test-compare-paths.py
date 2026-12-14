"""Compare two checked routes, including rejections and stale replay."""
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path("experiments/interpretations")
TURN = ROOT / "turn.maps"


def compare(left, a, u, right, b, v, *claim, ok=True):
    cmd = ["lake", "env", "lean", "--run", "scripts/ComparePaths.lean",
           left, a, u, right, b, v, "move", *claim]
    p = subprocess.run(cmd, text=True, capture_output=True)
    if p.returncode != (0 if ok else 1) or (not ok and p.stdout):
        raise AssertionError(f"{cmd}\n{p.stderr}\n{p.stdout}")
    return p.stdout if ok else p.stderr


class Comparison(unittest.TestCase):
    def test_parity(self):
        text = compare(TURN, "basic", "0:1:0:1", TURN, "changed", "0:1:0:1", "all")
        self.assertIn("Fork.Evidence", text)

    def test_observations(self):
        exact = "0:1:2:3"
        self.assertIn("failed comparison for turn", compare(
            TURN, "basic", exact, TURN, "changed", exact, "all", ok=False))
        self.assertIn("(.separate 0 1 0 1 3 1)", compare(
            TURN, "basic", exact, TURN, "changed", exact, "separate", "0", "1", "0", "1", "3", "1"))
        for a, b, c in [("0", "1", "3"), ("1", "0", "1"), ("4", "1", "3")]:
            self.assertIn("expected related inputs", compare(
                TURN, "basic", exact, TURN, "changed", exact, "separate", a, b, "0", "1", c, "3", ok=False))
        self.assertIn("expected related inputs", compare(
            TURN, "basic", "0:1:0:1", TURN, "changed", "0:1:0:1",
            "separate", "0", "1", "0", "1", "3", "1", ok=False))
        same = "0:0:1:1"
        self.assertIn("failed comparison for turn", compare(
            TURN, "basic", same, TURN, "basic", same, "all", ok=False))
        self.assertIn("(.separate 0 0 1 0 2 1)", compare(
            TURN, "basic", same, TURN, "basic", same, "separate", "0", "0", "1", "0", "2", "1"))
        empty = (TURN, "basic", "0:0:0:0", TURN, "changed", "1:1:1:1")
        self.assertIn("no related inputs", compare(*empty, "all", ok=False))
        self.assertIn(".empty", compare(*empty, "empty"))

    def test_input_and_models(self):
        with tempfile.TemporaryDirectory() as folder:
            other = Path(folder) / "right.maps"

            def ask(a, b, ok=True):
                return compare(TURN, "basic", a, other, "basic", b, "all", ok=ok)

            text = TURN.read_text()
            other.write_text(text.replace("return x", "return z"))
            self.assertIn("identical source", ask("0:1:0:1", "0:1:0:1", ok=False))
            other.write_text(text.replace("shift 2 3 0 1", "fixed 2 3 0 1"))
            self.assertIn("expected table for shift", ask("0:1:0:1", "0:1:0:1", ok=False))
            other.write_text(text.split("size 4")[0] +
                             "size 2\nmodel basic\ndiff 0 1 1 0\nshift 0 1\nzero 0\n"
                             "model unused\ndiff 0 1 1 0\nshift 0 1\nzero 0\n")
            self.assertIn("expected 2 labels", ask("0:1:0:1", "0", ok=False))
            self.assertIn(".all", ask("0:1:0:1", "0:1"))

    def test_constant_and_replay(self):
        with tempfile.TemporaryDirectory() as folder:
            left = Path(folder) / "left.maps"
            right = Path(folder) / "right.maps"
            text = TURN.read_text().replace("return x", "return z")
            left.write_text(text)
            right.write_text(text.replace("return seed", "let z seed\nreturn mix:z:z"))
            identity = "0:1:2:3"
            self.assertIn("failed comparison for start", compare(
                left, "basic", identity, right, "basic", identity, "all", ok=False))
            self.assertIn("(.separate 0 0 0 0 0 2)", compare(
                left, "basic", identity, right, "basic", identity,
                "separate", "0", "0", "0", "0", "0", "2"))
            self.assertIn(".all", compare(
                left, "changed", identity, right, "changed", identity, "all"))
            proof = Path(folder) / "Replay.lean"
            proof.write_text(compare(left, "basic", "0:1:0:1", right, "basic", "0:1:0:1", "all"))
            for code in (0, 1):
                if code:
                    right.write_text(text)
                p = subprocess.run(["lake", "env", "lean", "-EhasSorry", proof],
                                   text=True, capture_output=True)
                self.assertEqual(p.returncode, code, p.stdout + p.stderr)
                if code:
                    self.assertIn("error:", p.stdout + p.stderr)


if __name__ == "__main__":
    unittest.main()
