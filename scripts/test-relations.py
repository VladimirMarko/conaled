"""Exercise user-defined comparisons through the public command and Lean."""
from pathlib import Path
import subprocess
import tempfile
import unittest


PATHS = Path("experiments/theory-files/paths.relations")


def invoke(*args, source=PATHS, ok=True):
    cmd = ["lake", "env", "lean", "--run", "scripts/Relations.lean", source, *args]
    p = subprocess.run(cmd, text=True, capture_output=True)
    if p.returncode != (0 if ok else 1) or (not ok and p.stdout):
        raise AssertionError(f"{cmd}\n{p.stdout}\n{p.stderr}")
    return p.stdout if ok else p.stderr


class Comparisons(unittest.TestCase):
    def test_direct(self):
        result = invoke("check", "direct", "negative", "0", "0", "1", "1")
        self.assertIn("bit -> shade: reflect ok", result)
        self.assertIn("bit 1 ~ shade 2", result)

    def test_legal_bridge(self):
        result = invoke("check", "path", "negative", "0", "0", "1", "1")
        self.assertIn("bit -> tone: reflect ok", result)
        self.assertIn("tone -> shade: reflect ok", result)
        self.assertIn("bit -> tone: all related targets legal for legal sources failed", result)
        self.assertIn("tone input 1 1, result 1", result)
        self.assertIn("bit 1 ~ shade 2", result)
    def replay(self, proof, ok=True):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Replay.lean"
            path.write_text(proof)
            p = subprocess.run(["lake", "env", "lean", "-EhasSorry", path],
                               text=True, capture_output=True)
            self.assertEqual(p.returncode == 0, ok, p.stdout + p.stderr)

    def test_emit(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "copy.relations"
            path.write_text(PATHS.read_text())
            proof = invoke("emit", "path", "negative", "0", "0", "1", "1", source=path)
            self.assertIn('Verified source "path" "negative" ⟨0, 0, 1, 1⟩ (.success 1 2)', proof)
            self.replay(proof)
            self.replay(proof.replace('"path"', '"strict"'), ok=False)
            self.replay(proof.replace("(.success 1 2)", "(.success 1 1)"), ok=False)
            path.write_text(PATHS.read_text().replace("0 3 3", "3 3 3"))
            self.replay(proof, ok=False)
    def test_counterexample(self):
        args = ["strict", "negative", "0", "0", "1", "1"]
        result = invoke("check", *args, ok=False)
        self.assertIn("reflect failed", result)
        self.assertIn("bit 1 !~ shade 2", result)
        proof = invoke("refute", *args)
        self.assertIn("(.counter 1 2)", proof)
        self.replay(proof)
        invoke("refute", "direct", *args[1:], ok=False)
    def test_missing(self):
        for y, msg, status in [("3", "no intermediate witness", "absent"),
                               ("0", "witnesses exist but no legal middle input", "blocked")]:
            with self.subTest(y=y):
                args = ["path", "negative", "0", "0", y, "1"]
                self.assertIn(msg, invoke("check", *args, ok=False))
                proof = invoke("missing", *args)
                self.assertIn(f"(.{status})", proof)
                self.replay(proof)
        invoke("missing", "path", "negative", "0", "0", "1", "1", ok=False)
    def edited(self, before, after, *args):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "edited.relations"
            text = PATHS.read_text()
            self.assertIn(before, text)
            path.write_text(text.replace(before, after))
            return invoke(*args, source=path, ok=False)

    def test_wrong_matrix(self):
        args = ["check", "path", "negative", "0", "0", "1", "1"]
        self.assertIn("expected 6 entries", self.edited("tone 1 1 0", "tone 1 0", *args))
        self.assertIn("entries 0 or 1", self.edited("tone 1 1 0", "tone 1 2 0", *args))
        self.assertIn("common middle", self.edited("blur split", "split blur", *args))

    def test_bad_middle_range(self):
        args = ["check", "path", "negative", "0", "0", "1", "1"]
        result = self.edited("0 3 3", "0 2 3", *args)
        self.assertIn("tone: range failed", result)
        self.assertIn("tone input 1 1, result 1", result)

    def test_illegal_right(self):
        args = ["check", "blur", "negative", "0", "0", "0", "0"]
        result = invoke(*args, ok=False)
        self.assertIn("tone: input failed", result)
        self.assertIn("bit: input ok", result)
        invoke("missing", *args[1:], ok=False)
    def test_fault(self):
        src = PATHS.with_name("author.relations")
        result = invoke("check", "gap", "dashboard", "0", "0", "0", "0", source=src, ok=False)
        self.assertIn("peak failed at (0,1) ~ (2,1): 1 !~ 2", result)
        self.assertIn("summary 0 ~ warehouse 0", result)

if __name__ == "__main__":
    unittest.main()
