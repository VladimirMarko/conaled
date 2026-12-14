"""Check positive middle traces, failed laws and edits through the public command."""
from pathlib import Path
import subprocess
import tempfile
import unittest

FILES = Path("experiments/theory-files")
TOGGLE = FILES / "toggle.relations"


def emit(mode, request="any go 0 0 0 0", src=TOGGLE, *, ok=True):
    p = subprocess.run(["lake", "env", "lean", "--run", "scripts/TraceRelation.lean",
                        src, *request.split(), *mode.split()], text=True, capture_output=True)
    if p.returncode != (0 if ok else 1) or (not ok and p.stdout):
        raise AssertionError(f"{p.args}\n{p.stdout}\n{p.stderr}")
    return p.stdout if ok else p.stderr


class Traces(unittest.TestCase):
    def test_choice(self):
        early = emit("ascending")
        late = emit("descending")
        manual = emit("supplied middle 1 1 0")
        self.assertIn('⟨.ascending, ⟨"middle", 0, 0, 1⟩, 0, 0⟩', early)
        self.assertIn('⟨.descending, ⟨"middle", 1, 1, 0⟩, 0, 0⟩', late)
        self.assertIn('⟨.supplied, ⟨"middle", 1, 1, 0⟩, 0, 0⟩', manual)

    def test_refusals(self):
        self.assertIn("multiple legal", emit("unique", ok=False))
        for item in ["middle 0 0 0", "middle 2 0 1", "m 0 0 1"]:
            self.assertIn("invalid middle", emit("supplied " + item, ok=False))
        self.assertIn("check edge laws", emit("unique", "hidden go 0 0 0 0", ok=False))
        self.assertIn("through a middle", emit("ascending", "flat go 0 0 0 0", ok=False))

    def test_missing(self):
        path = FILES / "paths.relations"
        for y in [0, 3]:
            request = f"path negative 0 0 {y} 1"
            self.assertIn("no legal middle", emit("ascending", request, path, ok=False))
        self.assertIn("invalid middle", emit("supplied tone 0 1 1",
                                             "path negative 0 0 0 1", path, ok=False))

    def test_dashboard(self):
        request = "cascade dashboard 0 0 1 1"
        src = FILES / "author.relations"
        self.assertIn('⟨"shelf", 0, 0, 0⟩, 0, 1⟩', emit("ascending", request, src))
        self.assertIn('⟨"shelf", 1, 1, 1⟩, 0, 1⟩', emit("descending", request, src))
        self.assertIn('⟨.unique, ⟨"shelf", 0, 0, 0⟩', emit("unique", "cascade dashboard 0 0 0 0", src))

    def test_replay(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder) / "sample.relations"
            source.write_text(TOGGLE.read_text())
            proof = emit("ascending", src=source)

            def replay(text, ok):
                file = source.with_suffix(".lean")
                file.write_text(text)
                p = subprocess.run(["lake", "env", "lean", "-EhasSorry", file],
                                   text=True, capture_output=True)
                self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
                if not ok:
                    self.assertIn("error:", p.stdout + p.stderr)

            replay(proof, True)
            replay(proof.replace(".ascending", ".descending"), False)
            replay(proof.replace(".ascending", ".unique"), False)
            replay(proof.replace('"middle", 0, 0, 1', '"middle", 0, 0, 0'), False)
            source.write_text(TOGGLE.read_text().replace("step 1 0", "step 0 1"))
            replay(proof, False)


if __name__ == "__main__":
    unittest.main()
