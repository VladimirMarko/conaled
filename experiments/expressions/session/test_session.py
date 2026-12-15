"""Run from project root with the draw providers on LEAN_PATH."""
import json
import os
import tempfile
from pathlib import Path
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
PROJECT = Path(sys.argv.pop(1)).resolve()


class Use(unittest.TestCase):
    def test_alternating(self):
        self.alternate([])

    def test_reload(self):
        self.alternate(["--reload"])

    def alternate(self, flags):
        requests = [["shared", "-", "1", "01"], ["twice", "-", "1", "01"],
                    ["twice"], ["shared", "-", "1", "10"]]
        result = subprocess.run(
            ["python3", HERE / "session.py", *flags, PROJECT / "Draw.forms", "shared", "twice"],
            text=True, capture_output=True,
            input="".join(json.dumps(r)+"\n" for r in requests))
        self.assertEqual(result.returncode, 0, result.stderr)
        replies = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertEqual(len(replies), 4)
        self.assertEqual(replies[0], ["ok", "word 00, tape 1, saved 11"])
        self.assertEqual(replies[1], ["ok", "word 01, tape -, saved 11"])
        self.assertEqual(replies[2][0], "error")
        self.assertEqual(replies[3], ["ok", "word 11, tape 0, saved 11"])


class Owner(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.folder = Path(root.name)
        self.env = os.environ.copy()
        self.env["LEAN_PATH"] = root.name + os.pathsep + self.env.get("LEAN_PATH", "")
        self.main = self.folder / "Main.forms"
        self.main.write_text("""(library (Examples ProjectEntry) (AuthorProject parseOne) parse)
(library (Examples ProjectEntry) (AuthorProject showOne) display)
(library (Examples ProjectEntry) (String) Text)
(from Provider selected execute)
(from Neighbor neighbor unused)
(use Equal same Truth)
(def expected ((x Text) (y Text)) Truth (Equal Text y (execute x)))
(prove checked ((x Text)) (expected x (execute x)) (same Text (execute x)))
(entry echo execute expected checked parse display)
""")
        (self.folder / "echo.expected").write_text("""Projects.P_Main.entry_echo
Projects.P_Provider.user_selected
Projects.P_Main.user_expected
Projects.P_Main.user_checked
AuthorProject.parseOne
AuthorProject.showOne
""")
        (self.folder / "Provider.forms").write_text("""(library (Facade) (act) call)
(library (Init) (String) Text)
(def selected ((x Text)) Text (call x))
""")
        (self.folder / "Neighbor.forms").write_text("""(library (Other) (sibling) flag)
(library (Init) (Bool) Bit)
(def neighbor () Bit flag)
""")
        (self.folder / "Facade.lean").write_text("import Tone\n")
        (self.folder / "Other.lean").write_text("""import Tone
instance (priority := high) loud : Tone where
  value := "loud"
def sibling := true
""")
        self.tone("soft")

    def tone(self, value):
        (self.folder / "Tone.lean").write_text(f"""class Tone where
  value : String
instance soft : Tone where
  value := "soft"
@[noinline] def act [Tone] (x : String) : String := if x == "x" && Tone.value == "soft" then "{value}" else Tone.value
""")
        self.compile("Tone", "Facade", "Other")

    def compile(self, *modules):
        cmd = 'cd "$1"; shift; for m; do lean -j1 -EhasSorry -o "$m.olean" "$m.lean"; done'
        subprocess.run(["lake", "env", "bash", "-eu", "-c", cmd, "_", self.folder, *modules],
                       env=self.env, check=True)

    def command(self):
        return ["python3", HERE / "session.py", self.main, "echo"]

    def rejected(self, why):
        p = subprocess.run(self.command(), text=True, env=self.env,
                           input='["echo","x"]\n', capture_output=True)
        self.assertNotEqual(p.returncode, 0, p.stdout)
        self.assertIn(why, p.stdout+p.stderr)
        self.assertNotIn('["ok"', p.stdout)

    def test_redirect(self):
        self.main.write_text(self.main.read_text().replace(
            "(entry echo execute", "(def alias ((s Text)) Text (execute s))\n(entry echo alias"))
        self.rejected("entry mismatch")

    def test_proof(self):
        self.main.write_text(self.main.read_text().replace(
            "(same Text (execute x))", "(same Text x)"))
        self.rejected("Type mismatch")

    def test_indirect(self):
        # Facade can transitively import a provider under a generated name.
        (self.folder / "AuthorFile_Neighbor.lean").write_text(
            "import Tone\ndef dependency := true\n")
        (self.folder / "Facade.lean").write_text(
            "import AuthorFile_Neighbor\ndef actual := dependency\n")
        self.compile("AuthorFile_Neighbor", "Facade")
        self.rejected("would shadow AuthorFile_Neighbor")

    def test_current(self):
        cmd = self.command() + ["--require-current"]
        p = subprocess.run(cmd, text=True, env=self.env, input="", capture_output=True)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("--require-current", p.stderr)

    def test_stale(self):
        path = self.folder / "offer"
        subprocess.run(["python3", "scripts/forms-project.py", "emit", self.main, path],
                       check=True, env=self.env)
        cmd = self.command() + ["--translation", path]
        def trial():
            return subprocess.run(cmd, text=True, env=self.env,
                                  input='["echo","x"]\n', capture_output=True)
        original = trial()
        self.assertEqual(original.returncode, 0, original.stderr)
        self.assertEqual(json.loads(original.stdout), ["ok", "soft"])
        provider = self.folder / "Provider.forms"
        provider.write_text(provider.read_text() + "\n")
        changed = trial()
        self.assertNotEqual(changed.returncode, 0)
        self.assertIn("stale translation", changed.stderr)
        self.assertNotIn('["ok"', changed.stdout)

    def test_open(self):
        self.switch(False)

    def test_reopen(self):
        self.switch(True)

    def switch(self, reload):
        cmd = self.command() + (["--reload"] if reload else [])
        with subprocess.Popen(cmd, text=True, env=self.env,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            def reply():
                print('["echo", "x"]', file=proc.stdin, flush=True)
                return json.loads(proc.stdout.readline())

            try:
                self.assertEqual(reply(), ["ok", "soft"])
                self.tone("changed")
                self.assertEqual(reply(), ["ok", "soft"])
            finally:
                proc.stdin.close()
            self.assertEqual(proc.wait(timeout=30), 0)
        fresh = subprocess.run(self.command(), input='["echo", "x"]\n', text=True,
                               env=self.env, capture_output=True, check=True)
        self.assertEqual(json.loads(fresh.stdout), ["ok", "changed"])


if __name__ == "__main__":
    unittest.main()
