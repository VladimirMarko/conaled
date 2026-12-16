"""Show the captured Lean transcript without JSON framing."""
import json
from pathlib import Path
import sys

from focus import verified


def full(folder):
    meta = verified(folder)
    raw = (folder / "messages").read_text()
    if meta.get("frontend"):
        print(raw)
        return
    for message in map(json.loads, raw.splitlines()):
        pos = message["pos"]
        print(f'{message["fileName"]}:{pos["line"]}:{pos["column"]}', message["severity"])
        print(message["data"])
    print((folder / "stderr").read_text(), end="")


if __name__ == "__main__":
    full(Path(sys.argv[1]))
