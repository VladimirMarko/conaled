"""Replay against current files, including requests using older compiled inputs."""
from pathlib import Path
import subprocess
import tempfile
import unittest

FIXTURES = Path("experiments/interpretations")


class Prepared(unittest.TestCase):
    def test_shared_prepared(self):
        combined = self.root / "all"
        files = ("source", "routes", "target", "models")
        data = b"".join((FIXTURES / "sharing" / (n + ".paths")).read_bytes() for n in files)
        combined.write_bytes(data)
        cmd = ["lake", "env", "lean", "--run", "scripts/Shared.lean", combined, "--"]
        prepared = subprocess.check_output([*cmd, "prepare", "0"], text=True)
        self.check("PreparedInput0", prepared)
        args = ["forward", "move", "goal", "test", "flipBack:stopped", "0:0:0:2:2:2:1:1:1"]
        request = subprocess.check_output([*cmd, "reuse", *args], text=True)
        self.check("Reused", request)
        combined.write_bytes(data + b"\n")
        self.assertIn("string literal does not match", self.check("Changed", request, False))

    def test_inline(self):
        replay = self.emit(self.maps, self.proofs, "inline", "goal", "test")
        self.check("Inline", replay)
        self.check("WrongProof", replay.replace('"flipBack", "stopped"', '"alternate", "stopped"'), False)
        original = self.proofs.read_bytes()
        for name, change in [
            ("Whitespace", original + b"\n"),
            ("Earlier", original.replace(b"let w start", b"let w step:x", 1)),
            ("Selected", original.replace(b"spinBack flipped", b"spinBack alternate")),
        ]:
            self.assertNotEqual(change, original)
            self.proofs.write_bytes(change)
            self.assertIn("string literal does not match", self.check(name, replay, False))
        self.proofs.write_bytes(original)
        self.maps.write_text(self.maps.read_text().replace("spin:a", "reset:a"))
        counter = self.emit(self.maps, self.proofs, "inline-counter", "undo", "test", "1", "0")
        self.check("Refute", counter)
        self.check("BadRefutation", counter.replace("(.counter 1 0", "(.counter 0 0"), False)

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.maps = self.copy("spin.maps")
        self.proofs = self.copy("spin.proofs")

    def copy(self, name):
        path = self.root / name
        path.write_bytes((FIXTURES / name).read_bytes())
        return path

    def emit(self, *args):
        p = subprocess.run(["lake", "env", "lean", "--run", "scripts/Derive.lean", *args],
                           capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stderr + p.stdout)
        return p.stdout

    def check(self, name, source, ok=True):
        path = self.root / (name + ".lean")
        path.write_text(source)
        p = subprocess.run(["lake", "env", "bash", "-c",
                            'export LEAN_PATH="$1:$LEAN_PATH"; '
                            'lean -EhasSorry -j1 -R "$1" -o "$1/$2.olean" "$1/$2.lean"',
                            "_", self.root, name], text=True, capture_output=True)
        self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
        if not ok:
            self.assertIn("error", p.stdout + p.stderr)
        return p.stdout + p.stderr

    def test_characters(self):
        original = "alpha β\nsecond row\nsecond row\nlast value\n"
        text = self.root / "entry.txt"
        text.write_text(original)
        witness = self.emit("prepare-characters", "theory", text)
        self.check("PreparedTheory", witness)
        self.check("Wrong", witness.replace('["alpha"', '["other"', 1), False)
        for changed in [original.replace("alpha β", "alpha\tβ"),
                        original.replace("\n", "", 1),
                        original.replace("second row\n", "", 1),
                        original.replace("alpha β\nsecond row", "second row\nalpha β"),
                        original.rstrip(), original.replace("last value", "last edit")]:
            with self.subTest(changed=changed):
                text.write_text(changed)
                message = self.check("Stale", witness, False)
                self.assertIn("string literal does not match", message)
        text.write_text("α\tβ\n\nα\tβ\n")
        self.check("Tabs", self.emit("prepare-characters", "theory", text))

    def test_edited_selection(self):
        def compile_input(role, path):
            self.check("Prepared" + role.title(), self.emit("prepare-characters", role, path))

        compile_input("maps", self.maps)
        compile_input("proofs", self.proofs)
        first = self.emit(self.maps, self.proofs, "reuse", "goal", "test")
        self.check("First", first)
        revised = self.proofs.read_text().replace("spinBack flipped", "spinBack alternate")
        self.proofs.write_text(revised)
        other = self.emit(self.maps, self.proofs, "reuse", "goal", "test")
        self.check("Stale", other, False)
        compile_input("proofs", self.proofs)
        self.check("New", other)
        self.check("Old", first, False)
        self.check("WrongLeaf", other.replace('"alternate", "stopped"', '"flipBack", "stopped"'), False)

        self.maps.write_text(self.maps.read_text().replace("spin:a", "reset:a"))
        compile_input("maps", self.maps)
        counter = self.emit(self.maps, self.proofs, "reuse-counter", "undo", "test", "1", "0")
        self.check("Counter", counter)
        self.check("BadCounter", counter.replace("(.counter 1 0", "(.counter 0 0"), False)

    def prepare(self, role, path):
        self.check("Prepared" + role.title(), self.emit("prepare", role, path))

    def test_short_spacing(self):
        tiny = self.root / "short"
        tiny.write_text("a b")
        self.prepare("theory", tiny)
        source = ('import PreparedTheory\nopen SquareKit.FiniteTheory\n'
                  'def current := include_str "short"\n'
                  'example : rows current = PreparedTheory.data := PreparedTheory.current current rfl\n')
        self.check("Small", source)
        tiny.write_text("a  b")
        self.check("Small", source, False)

    def test_replay(self):
        prepared = self.emit("prepare", "maps", self.maps)
        self.check("Tampered", prepared.replace('["op", "step"', '["op", "other"', 1), False)
        self.check("PreparedMaps", prepared)
        self.prepare("proofs", self.proofs)
        goal = self.emit(self.maps, self.proofs, "reuse", "goal", "test")
        self.check("Goal", goal)
        self.check("New", self.emit(self.maps, self.proofs, "reuse", "exchanged", "simple"))
        self.check("Rename", goal.replace('"goal"', '"absent"'), False)
        self.check("Statement", goal.replace('"flipBack", "stopped"', '"alternate", "stopped"'), False)

        text = self.proofs.read_text()
        for edit in [text.replace("send resting stopped", "send resting missing"),
                     text.rstrip(), text.replace("law undo", "law  undo"),
                     text.replace("law undo", "law\tundo"), text.replace("\n", "\r\n")]:
            with self.subTest(edit=repr(edit[-25:])):
                self.proofs.write_text(edit)
                self.check("Stale", goal, False)

        self.proofs.write_text(text.replace("law undo", "law  undo"))
        self.prepare("proofs", self.proofs)
        self.check("Spacing", goal)

        self.proofs.write_text(text.replace("send spinBack flipped", "send spinBack alternate"))
        revised = self.emit(self.maps, self.proofs, "reuse", "goal", "test")
        self.check("Missing", revised, False)
        self.prepare("proofs", self.proofs)
        self.check("Old", goal, False)
        self.check("Updated", revised)

        self.maps.write_text(self.maps.read_text().replace("spin:a", "reset:a"))
        refute = self.emit(self.maps, self.proofs, "reuse-counter", "undo", "test", "1", "0")
        self.check("StaleMaps", refute, False)
        self.prepare("maps", self.maps)
        self.check("Refuted", refute)
        self.check("BadResult", refute.replace("(.counter 1 0", "(.counter 0 0"), False)


if __name__ == "__main__":
    unittest.main()
