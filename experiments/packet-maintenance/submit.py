"""Keep the submitted sources and checker output for each invocation."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
os.umask(0o077)
index = 1 + len(list(here.glob("try-*")))
if index > 6:
    raise SystemExit("submission limit")
if sys.argv[1:] not in ([], ["--hint"]):
    raise SystemExit("expected no argument or --hint")
aim = here / "Prediction.md"
if not aim.is_file() or not aim.read_text().strip():
    raise SystemExit("write Prediction.md before checking")
out = here / f"try-{index}"
out.mkdir()
for f in [aim, *here.glob("*.lean")]:
    shutil.copyfile(f, out / f.name)
(out / "mode").write_text("hint\n" if sys.argv[1:] else "build\n")
start = time.monotonic()
run = subprocess.run(
    [sys.executable, "-B", str(here / "check.py"), str(out), *sys.argv[1:]],
    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
)
log = run.stdout.replace(str(here), "ARM").replace(str(Path.cwd()), "REPO")
(out / "check.log").write_text(log)
(out / "status").write_text(f"{run.returncode} {time.monotonic()-start:.3f}\n")
print(log, end="")
sys.exit(run.returncode)
