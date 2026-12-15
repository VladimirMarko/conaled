"""Exercise the project commands on ordinary author files."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("forms-project.py")


class Projects(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.root = Path(root.name)
        self.main = self.root / "Main.forms"

    def call(self, mode, *args, ok=True):
        p = subprocess.run(["python3", SCRIPT, mode, self.main, *args],
                           capture_output=True, text=True, env=getattr(self, "env", None))
        self.assertEqual(p.returncode, 0 if ok else 1, p.stdout + p.stderr)
        return p.stdout + p.stderr

    def test_local_names(self):
        for name, value in [("First", "red"), ("Second", "blue")]:
            (self.root / f"{name}.forms").write_text(
                f"(use Letter {value})\n(def chosen () Letter {value})\n")
        self.main.write_text("""(from First chosen x)
(from Second chosen y)
(use Letter red blue Equal same)
(prove left () (Equal Letter x red) (same Letter red))
(prove right () (Equal Letter y blue) (same Letter blue))
""")
        self.assertIn("user_right", self.call("check"))

    def test_cycle(self):
        self.main.write_text("(from Sub a b)")
        (self.root / "Sub.forms").write_text("(from Main b a)")
        self.assertIn("Main -> Sub -> Main", self.call("check", ok=False))

    def test_missing(self):
        self.main.write_text("(from Sub absent x)\n(use Letter red)\n(def y () Letter red)")
        (self.root / "Sub.forms").write_text("(use Letter red)\n(def a () Letter red)")
        self.assertIn("Main.forms:1: missing Sub.absent", self.call("check", ok=False))

    def test_ambiguous(self):
        self.main.write_text("(from Sub a b)\n(from Sub c b)")
        (self.root / "Sub.forms").write_text(
            "(use Letter red blue)\n(def a () Letter red)\n(def c () Letter blue)")
        self.assertIn("Main.forms:2: duplicate name b", self.call("check", ok=False))

    def test_suffix(self):
        self.main.write_text("(use Letter red)\n(def a () Letter red)")
        self.main = self.main.with_suffix(".txt")
        self.assertIn("expected .forms", self.call("check", ok=False))

    def test_library(self):
        self.main.write_text("""(library (Examples WordLookup) (StackMachine Wiring start) begin)
(library (Examples WordLookup) (StackMachine Wiring Plan) P)
(def initial () P begin)
""")
        self.assertIn("user_initial", self.call("check"))

    def test_unused(self):
        self.main.write_text("""(library (Examples WordLookup) (StackMachine Wiring absent) unused)
(use Letter red)
(def a () Letter red)
""")
        self.assertIn("absent", self.call("check", ok=False))

    def test_replay(self):
        sub = self.root / "Sub.forms"
        sub.write_text("(use Letter red)\n(def a () Letter red)")
        self.main.write_text("(from Sub a b)\n(use Letter)\n(def y () Letter b)")
        artifact = self.root / "Selected"
        self.call("emit", artifact)
        self.assertIn("user_y", self.call("replay", artifact))
        sub.write_text(sub.read_text() + "\n")
        self.assertIn("stale", self.call("replay", artifact, ok=False))

    def echo(self):
        self.main.write_text("""(library (Examples ProjectEntry) (AuthorProject parseOne) parse)
(library (Examples ProjectEntry) (AuthorProject showOne) display)
(library (Examples ProjectEntry) (String) Text)
(use Equal same Truth)
(def execute ((x Text)) Text x)
(def expected ((x Text) (y Text)) Truth (Equal Text x y))
(prove checked ((x Text)) (expected x (execute x)) (same Text x))
(entry echo execute expected checked parse display)
""")

    def test_run(self):
        self.echo()
        self.assertEqual("fresh value\n", self.call("run", "echo", "fresh value"))

    def test_inspect(self):
        self.echo()
        expected = self.root / "expected"
        expected.write_text("""Projects.P_Main.entry_echo
Projects.P_Main.user_execute
Projects.P_Main.user_expected
Projects.P_Main.user_checked
AuthorProject.parseOne
AuthorProject.showOne
""")
        self.assertIn("entry_echo", self.call("inspect", expected))
        self.main.write_text(self.main.read_text().replace(
            "(entry echo execute", "(def other ((x Text)) Text x)\n(entry echo other"))
        self.assertIn("entry mismatch", self.call("inspect", expected, ok=False))

    def test_assembled(self):
        self.echo()
        self.main.rename(self.root / "Provider.forms")
        self.main.write_text("""(from Provider execute run)
(from Provider expected spec)
(from Provider checked proof)
(library (Examples ProjectEntry) (AuthorProject parseOne) parse)
(library (Examples ProjectEntry) (AuthorProject showOne) display)
(entry selected run spec proof parse display)
""")
        self.assertEqual("joined\n", self.call("run", "selected", "joined"))

    def test_evidence(self):
        self.echo()
        original = self.main.read_text()
        self.assertIn("unknown entry", self.call("run", "absent", "x", ok=False))
        self.assertIn("expected one argument", self.call("run", "echo", ok=False))
        self.main.write_text(original.replace("checked parse", "missing parse"))
        self.assertIn("Main.forms:8: unknown name missing", self.call("check", ok=False))
        self.main.write_text(original.replace("checked parse", "execute parse"))
        self.assertIn("type mismatch", self.call("run", "echo", "x", ok=False).lower())

    def test_root(self):
        self.echo()
        self.main.rename(self.root / "Sub.forms")
        self.main.write_text("(from Sub execute x)\n(use Letter red)\n(def d () Letter red)")
        expected = self.root / "expected"
        expected.write_text("""Projects.P_Sub.entry_echo
Projects.P_Sub.user_execute
Projects.P_Sub.user_expected
Projects.P_Sub.user_checked
AuthorProject.parseOne
AuthorProject.showOne
""")
        self.assertIn("no such root entry", self.call("inspect", expected, ok=False))

    def test_provider(self):
        self.main.write_text("""(library (Init) (AuthorProject parseOne) read)
(library (Examples ProjectEntry) (String) Text)
(def echo ((s Text)) Text s)
""")
        self.assertIn("Main.forms:1: Init", self.call("check", ok=False))

    def test_snake(self):
        self.main.write_text("""(library (Init) (Nat add_comm) symmetry)
(library (Init) (Nat) Number)
(def echo ((i Number)) Number i)
""")
        self.assertIn("Nat.add_comm", self.call("check"))

    def test_provider_conflict(self):
        (self.root / "AuthorFile_A.lean").write_text(
            "def Projects.P_A.user_value := true\n")
        self.env = os.environ.copy()
        self.env["LEAN_PATH"] = str(self.root) + os.pathsep + self.env.get("LEAN_PATH", "")
        subprocess.run(["lake", "env", "bash", "-eu", "-c",
                        'cd "$1"; lean -j1 -EhasSorry -o AuthorFile_A.olean AuthorFile_A.lean',
                        "_", self.root], check=True, env=self.env)
        (self.root / "A.forms").write_text("(use Letter red)\n(def value () Letter red)")
        (self.root / "B.forms").write_text("""(library (AuthorFile_A) (Projects P_A user_value) old)
(use Letter)
(def selected () Letter old)
""")
        self.main.write_text("""(from A value unused)
(from B selected old)
(use Letter red Equal same)
(prove redirected () (Equal Letter old red) (same Letter red))
""")
        self.assertIn("B.forms:1: reserved", self.call("check", ok=False))

    def test_isolated(self):
        (self.root / "Tone.lean").write_text("""class Tone where
  value : String
instance soft : Tone where
  value := "soft"
def act [Tone] (_ : String) : String := Tone.value
""")
        (self.root / "Other.lean").write_text("""import Tone
instance (priority := high) loud : Tone where
  value := "loud"
def sibling := true
""")
        self.env = os.environ.copy()
        self.env["LEAN_PATH"] = str(self.root) + os.pathsep + self.env.get("LEAN_PATH", "")
        subprocess.run(["lake", "env", "bash", "-eu", "-c", """
cd "$1"
for f in Tone Other; do lean -j1 -EhasSorry -o "$f.olean" "$f.lean"; done
""", "_", self.root], check=True, env=self.env)
        (self.root / "Provider.forms").write_text("""(library (Tone) (act) call)
(library (Init) (String) Text)
(def selected ((x Text)) Text (call x))
""")
        (self.root / "Neighbor.forms").write_text("""(library (Other) (sibling) flag)
(library (Init) (Bool) Bit)
(def neighbor () Bit flag)
""")
        self.echo()
        source = self.main.read_text().replace(
            "(def execute ((x Text)) Text x)", "(from Provider selected execute)").replace(
            "(Equal Text x y)", "(Equal Text y (execute x))").replace(
            "(same Text x)", "(same Text (execute x))")
        self.main.write_text(source)
        self.assertEqual("soft\n", self.call("run", "echo", "x"))
        self.main.write_text(source + "(from Neighbor neighbor unused)\n")
        self.assertEqual("soft\n", self.call("run", "echo", "x"))


if __name__ == "__main__":
    unittest.main()
