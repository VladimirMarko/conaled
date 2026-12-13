"""Exercise the named cursor CLI after lake build Examples.NamedCursor."""
import subprocess
import unittest


class Cursor(unittest.TestCase):
    def invoke(self, source, *, success=True):
        p = subprocess.run(
            ["lake", "env", "lean", "--run", "scripts/NamedCursor.lean", *source.split()],
            text=True, capture_output=True, check=False,
        )
        self.assertEqual(p.returncode, 0 if success else 1, p.stdout + p.stderr)
        if success:
            return p.stdout
        self.assertEqual(p.stdout, "")
        return p.stderr

    def test_rejected(self):
        self.assertIn("position 3 past end 2", self.invoke(
            "input q 2,2 at 3 return q", success=False))
        self.assertIn("unknown queue r", self.invoke(
            "input q 7 at 0 let r rotate r return r", success=False))

    def test_rotation(self):
        out = self.invoke("input q 3,7,8,7 at 2 let r rotate q return r")
        self.assertIn("([7, 8, 7, 3], 2)", out)
        replay = subprocess.run(
            ["lake", "env", "lean", "-EhasSorry", "--stdin"],
            input=out, text=True, capture_output=True, check=False,
        )
        self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)

        forged = out.replace("([7, 8, 7, 3], 2)", "([7, 8, 7, 3], 0)", 1)
        self.assertNotEqual(forged, out)
        rejected = subprocess.run(
            ["lake", "env", "lean", "-EhasSorry", "--stdin"],
            input=forged, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(rejected.returncode, 0)

    def test_edits_and_shadowing(self):
        out = self.invoke("input q 3,7,8,7 at 4 let r rotate q let q drop r let r push:5 q return r")
        self.assertIn("([8, 7, 3, 5], 3)", out)

    def test_empty(self):
        out = self.invoke("input q [] at 0 let r rotate q return r")
        self.assertIn("([], 0)", out)


if __name__ == "__main__":
    unittest.main()
