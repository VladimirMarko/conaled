"""Check exact author routes and run the setter's independent observations."""
import subprocess
import sys
from pathlib import Path

CASES = {
    "base": [("10011", "1", "1", None), ("10111", "1", "1", "10111")],
    "one": [("00000001000", "0", "00", "00000001000"),
            ("1001011001001101", "0", "1", "10010110")],
    "two": [("00000000001", "0", "00", "00000000001"),
            ("0101001110100101", "0", "1", "01010011")],
}
# Exact placement matters. In the last release both names implement reversal.
ROUTES = {
    "one": ("upper s a b", "lower s (f (g r)) r"),
    "two": ("lower s b a", "upper s (g (f r)) r"),
}


def check_route(version, root):
    if version == "base":
        return
    saved, child = ROUTES[version]
    for ext in ["lean", "forms"]:
        path = f"Route.{ext}"
        old = (root / "base" / path).read_text().splitlines()
        new = (root / version / path).read_text().splitlines()
        if ext == "lean":
            old[-2] = f"  frame s ({saved}) (fun r => {child})"
        else:
            old[-1] = f"  (frame s ({saved}) (fn ((r (Part s))) ({child}))))"
        if new != old:
            sys.exit(f"unexpected route in {version}/{path}")


def display(word):
    if word is None:
        return "none"
    return "some [" + ", ".join("true" if c == "1" else "false" for c in word) + "]"


def run(version):
    for window, x, y, result in CASES[version]:
        got = subprocess.check_output(
            ["lean", "-j1", "--run", "Print.lean", window, x, y], text=True)
        expected = display(result)
        if got.split() != f"({expected}, {expected})".split():
            sys.exit(f"expected {expected} twice, got {got}")
        print(version, window, x, y, result)


if __name__ == "__main__":
    check_route(sys.argv[1], Path(__file__).resolve().parent)
    run(sys.argv[1])
