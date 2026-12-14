"""Exercise the disputed-pair command and its emitted kernel proof."""
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path("experiments/interpretations")
EXPLAIN = Path(__file__).with_name("Explain.lean")
FIXTURES = ROOT / "explanations"


class Explanation(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.work = Path(work.name)
        self.left = self.work / "left.maps"
        self.right = self.work / "right.maps"
        self.request = self.work / "dispute"
        self.job = (ROOT / "turn.maps").read_text()
        self.left.write_text(self.job)
        self.right.write_text(self.job)
        self.text = (FIXTURES / "turn.request").read_text()
        self.request.write_text(self.text)

    def emit(self, mode="query", ok=True):
        p = subprocess.run(["lake", "env", "lean", "--run", EXPLAIN,
                            self.left, self.right, self.request, mode],
                           text=True, capture_output=True)
        self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
        if not ok:
            self.assertFalse(p.stdout)
        return p.stdout if ok else p.stderr

    def test_binary(self):
        text = self.emit()
        self.assertIn('@turn((#0,#1))', text)
        self.assertIn('fits := false', text)
        self.assertIn('left := true', text)
        self.assertIn('right := true', text)
        self.assertIn('theorem checked', text)

    def replay(self, text, ok=True):
        path = self.work / "Replay.lean"
        path.write_text(text)
        p = subprocess.run(["lake", "env", "lean", "-EhasSorry", "-j1", path],
                           capture_output=True, text=True)
        self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
        if not ok:
            self.assertIn("decide", p.stdout + p.stderr)

    def test_replay(self):
        proof = self.emit()
        self.assertEqual(proof, self.emit("cache"))
        self.replay(proof)
        self.replay(proof.replace("@turn((#0,#1))", "@turn((#1,#0))"), ok=False)
        self.replay(proof.replace("fits := false", "fits := true"), ok=False)
        self.replay(proof.replace("(.leaf (1,1))", "(.leaf (0,0))"), ok=False)

    def test_edits(self):
        proof = self.emit()
        edited = self.job.replace("return mix:b:a", "return mix:a:b")
        self.right.write_text(edited)
        self.replay(proof, ok=False)
        changed = self.emit()
        self.assertNotIn('@turn((#0,#1))', changed)
        self.replay(changed)
        self.right.write_text(self.job)
        self.left.write_text(self.job.replace("model changed", "model unused"))
        self.replay(proof, ok=False)
        refreshed = self.emit()
        self.assertIn('@turn((#0,#1))', refreshed)
        self.replay(refreshed)
        self.request.write_text(self.text.replace("basic changed", "basic basic"))
        self.replay(refreshed, ok=False)
        self.assertIn("claim := .excluded", self.emit())

    def test_bad_requests(self):
        for old, new, msg in [("3 1", "4 1", "outside carriers"),
                              ("1:1", "1:1:1", "expected X:Y"),
                              ("basic changed", "basic gone", "unknown name"),
                              ("arbitrary", "all", "expected arbitrary or labels")]:
            self.request.write_text(self.text.replace(old, new))
            self.assertIn(msg, self.emit(ok=False))
        self.request.write_text(self.text)
        self.right.write_text((FIXTURES / "empty.maps").read_text())
        self.assertIn("different source vocabularies", self.emit(ok=False))

    def test_corner(self):
        empty = (FIXTURES / "empty.maps").read_text()
        self.left.write_text(empty)
        self.right.write_text(empty)
        corner = (FIXTURES / "corner.request").read_text()
        self.request.write_text(corner)
        proof = self.emit()
        self.assertIn("claim := .corner", proof)
        self.assertIn("fits := false", proof)
        self.replay(proof)
        self.request.write_text(corner.replace("labels", "arbitrary"))
        self.replay(proof, ok=False)
        answer = self.emit()
        self.assertIn("claim := .excluded", answer)
        self.assertIn("fits := true", answer)

    def test_unequal(self):
        self.left.write_text((FIXTURES / "constant.maps").read_text())
        self.right.write_text((FIXTURES / "small.maps").read_text())
        closed = (FIXTURES / "closed.request").read_text()
        self.request.write_text(closed)
        answer = self.emit()
        self.assertIn("@c(())", answer)
        self.assertIn("fits := true", answer)
        self.assertIn("left := false", answer)
        self.assertIn("right := false", answer)
        self.request.write_text(closed.replace("pair 0 1", "pair 1 1"))
        self.assertIn("@step(@c(()))", self.emit())
        self.request.write_text(closed.replace("pair 0 1", "pair 2 1"))
        self.assertIn("claim := .excluded", self.emit())
        other = closed.replace("first first", "first second").replace("pair 0 1", "pair 0 0")
        self.request.write_text(other)
        changed = self.emit()
        self.assertIn("left := false", changed)
        self.assertIn("right := true", changed)


if __name__ == "__main__":
    unittest.main()
