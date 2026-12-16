"""Run in a fresh isolated restore of the archived 29-module drill."""
from pathlib import Path
import os
import socket
import subprocess
import sys

DRILL = Path("/project/experiments/bootstrap")
LEAN = Path("/tool/bin/lean")


def main():
    if os.getpid() != 1 or socket.if_nameindex() != [(1, "lo")]:
        sys.exit("Expected PID 1 and only loopback in the isolated restore")
    print("Interfaces", socket.if_nameindex(), flush=True)
    os.chdir("/work")
    script = Path(__file__).with_name("offline.py")
    subprocess.run([sys.executable, "-I", script], check=True)
    subprocess.run([sys.executable, "-I", DRILL / "test.py", LEAN, "/packages"], check=True)


if __name__ == "__main__":
    main()
