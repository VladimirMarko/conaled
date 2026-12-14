"""Exercise expansion, changed cells and replay of claims tied to both inputs."""
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path("experiments/theory-files")
SOURCE = ROOT / "paths.groups"
DIRECT = ROOT / "paths.relations"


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


if __name__ == "__main__":
    unittest.main()
