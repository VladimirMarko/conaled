"""Exercise alias precision on disposable archived failures."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from shutil import copytree
import tempfile
import unittest

from focus import signature
from near import nearby, show


class Captured(unittest.TestCase):
    def test_selected(self):
        self.assertEqual(nearby(Path("failure")), [("left", 7, 4)])
        result = StringIO()
        with redirect_stdout(result):
            self.assertEqual(show(Path("failure")), 1)
        self.assertEqual(result.getvalue().count("@List.foldl "), 1)
        self.assertNotIn("@List.foldr ", result.getvalue())
        other = StringIO()
        with redirect_stdout(other):
            signature(Path("failure"), "right")
        self.assertIn("@List.foldr ", other.getvalue())
        with self.assertRaisesRegex(ValueError, "not a library alias"):
            signature(Path("failure"), "mark")

    def test_local_before_library(self):
        root = Path("localfail")
        self.assertEqual(nearby(root), [("same", 4, 33)])
        result = StringIO()
        with redirect_stdout(result):
            self.assertEqual(show(root), 1)
        text = result.getvalue()
        self.assertIn("Local.forms:2:65 A", text)
        self.assertNotIn("application 2:60 same", text)
        self.assertIn("application 4:33 same\nSquareKit.Author.same", text)

    def test_changed(self):
        for path, old, new in [
            ("Exercise.forms", "(mark Bit)", "(note Bit)"),
            ("Exercise.forms", "foldl", "foldr"),
            ("messages", "Bool", "Unit"),
            ("AuthorFile_Exercise.lean", "foldl", "foldr"),
        ]:
            with self.subTest(path=path, old=old), tempfile.TemporaryDirectory() as tmp:
                capture = copytree("failure", Path(tmp) / "copy")
                file = capture / path
                original = file.read_text()
                self.assertIn(old, original)
                file.write_text(original.replace(old, new))
                with self.assertRaisesRegex(ValueError, "stale capture"):
                    nearby(capture)


if __name__ == "__main__":
    unittest.main()
