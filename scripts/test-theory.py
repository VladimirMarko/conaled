"""Exercise the file author interface from the root of a development shell."""
from pathlib import Path
import subprocess
import tempfile
import unittest


SIGNALS = Path("experiments/theory-files/signals.theory")


class Theory(unittest.TestCase):
    def invoke(self, command, *, source=SIGNALS, code=0):
        result = subprocess.run(
            ["lake", "env", "lean", "--run", "scripts/Theory.lean", str(source), *command.split()],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(result.returncode, code, result.stdout + result.stderr)
        if code:
            self.assertEqual(result.stdout, "")
            return result.stderr
        return result.stdout

    def replay(self, out, *, succeeds=True):
        with tempfile.TemporaryDirectory() as folder:
            replay = Path(folder) / "Replay.lean"
            replay.write_text(out)
            p = subprocess.run(
                ["lake", "env", "lean", "-EhasSorry", str(replay)],
                capture_output=True, text=True, check=False,
            )
        self.assertEqual(p.returncode == 0, succeeds, p.stdout + p.stderr)

    def test_proof(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder) / "lamps.theory"
            source.write_text(SIGNALS.read_text())
            out = self.invoke("emit lamps blink", source=source)
            self.assertIn('Certified source "lamps" "blink"', out)
            self.assertIn("gold -> blue: flip under lit", out)
            self.assertIn("blue -> green: flip under lit", out)
            self.replay(out)
            self.replay(out.replace('Certified source "lamps"', 'Certified source "strict"'),
                        succeeds=False)
            source.write_text(source.read_text().replace("limit 3", "limit 2"))
            self.replay(out, succeeds=False)

    def edited(self, src, cmd, *, code=1):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "edit.theory"
            path.write_text(src)
            return self.invoke(cmd, source=path, code=code)

    def test_middle(self):
        # The endpoints agree even under exact observation. Both legs fail.
        src = SIGNALS.read_text().replace("model blue\nrest 0", "model blue\nrest 1")
        src = src.replace("model green\nrest 0\nflip 2", "model green\nrest 0\nflip 1")
        report = self.edited(src, "emit lamps blink")
        self.assertIn("gold -> blue: rest under lit failed", report)
        self.assertIn("blue -> green: rest under lit failed", report)
        mixed = src.replace("compare first gold blue lit", "compare first gold blue exact")
        self.assertIn("middle model and observation",
                      self.edited(mixed, "emit lamps blink"))

    def test_arity(self):
        src = SIGNALS.read_text()
        self.assertIn("wrong arity", self.edited(src.replace("flip:y", "flip:x:y"),
                                                 "run gold blink 0 1"))
        self.assertIn("expected 3 entries", self.edited(src.replace("tint 2 0 0", "tint 2"),
                                                       "run gold blink 0 1"))

    def test_bad_range(self):
        original = SIGNALS.with_name("extension.theory").read_text()
        narrow = original.replace("limit 1 3 3", "limit 1 2 3")
        out = self.edited(narrow, "compare supply loan 2 0")
        for name in ("borrower", "library"):
            self.assertIn(f"{name} result within limit failed at 1 0, got 2 outside Fin 2", out)
        self.assertIn("borrower 1 ~ library 1", out)
        fail = self.edited(narrow, "compare supply loan 1 1")
        self.assertIn("borrower legal, library illegal in Fin 2", fail)

    def test_substitution(self):
        # A v substituted under let v must stay free.
        capture = SIGNALS.read_text() + """
program shadow
let v rest
return x
subst pick shadow v x
"""
        self.assertIn("selected 2 : Fin 3", self.edited(capture, "run gold pick 0 2", code=0))
        self.assertIn("selected 0 : Fin 3", self.invoke("run gold exchanged 0 1"))
        self.assertIn("input 1 outside Fin 1", self.invoke("run gold keep 1 1", code=1))
        self.assertIn("result 1 outside Fin 1", self.invoke("run gold exchanged 1 0", code=1))
        self.assertIn("gold result within limit failed",
                      self.invoke("emit first exchanged", code=1))

    def test_refute(self):
        out = self.invoke("refute strict blink 0 2")
        self.assertIn('¬ Certified source "strict" "blink"', out)
        self.assertIn('"strict" "blink" 0 2 1 2', out)
        self.replay(out)
        self.assertIn("agree", self.invoke("refute strict blink 1 0", code=1))
        self.assertIn("agree", self.invoke("refute first blink 0 2", code=1))

    def test_observation(self):
        out = self.invoke("compare first blink 0 2")
        self.assertIn("flip under lit", out)
        self.assertIn("gold 1 ~ blue 2", out)
        msg = self.invoke("compare strict blink 0 2", code=1)
        self.assertIn("flip under exact", msg)
        self.assertIn("gold 1 !~ blue 2", msg)

    def test_execution(self):
        self.assertIn("selected 1 : Fin 3", self.invoke("run gold blink 0 2"))
        self.assertIn("selected 2 : Fin 3", self.invoke("run blue blink 0 2"))


if __name__ == "__main__":
    unittest.main()
