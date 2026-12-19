"""Check a packet submission in an empty local import directory."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--hint", action="store_true")
    parser.add_argument("--expect", type=Path)
    args = parser.parse_args()
    source = args.source.resolve()
    with tempfile.TemporaryDirectory() as work:
        env = dict(os.environ, LEAN_PATH=work + os.pathsep + os.environ["LEAN_PATH"])

        def check(path, *flags):
            start = time.monotonic()
            result = subprocess.run(
                ["lean", "-R", str(path.parent), "-EhasSorry", *flags, str(path)],
                env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            print(result.stdout.replace(str(path.parent) + "/", ""), end="")
            print(f"{path.name} {result.returncode} {time.monotonic() - start:.3f}s")
            result.check_returncode()

        def install(name):
            target = Path(work) / (name + ".olean")
            check(source / (name + ".lean"), "-o", str(target))
            print(f"{name}.olean {target.stat().st_size} bytes")

        install("Provider")
        if args.hint:
            check(source / "Hint.lean")
            return
        install("Entry")
        check(source / "Main.lean", "--run")
        if args.expect is not None:
            check(args.expect.resolve())


if __name__ == "__main__":
    main()
