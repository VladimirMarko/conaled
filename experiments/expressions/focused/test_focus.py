"""End-to-end checks of the focused diagnostic driver."""
from pathlib import Path
import subprocess
import sys


def check(code, *args):
    run = subprocess.run([sys.executable, "-B", "focus.py", *args],
                         text=True, capture_output=True)
    if run.returncode != code:
        raise RuntimeError(run.stdout + run.stderr)
    return run.stdout


failure = check(1, "Elim.forms", "failure")
print(failure)
for expected in ["27:39 v", "27:41 op", "implicit lambda"]:
    if expected not in failure:
        raise ValueError(expected)
if len(failure.encode()) > 1300:
    raise ValueError("too much context")
if check(1, "read", "failure") != failure:
    raise ValueError("reread did not reproduce the diagnostic")

relay = check(1, "Relay.forms", "relay")
print(relay)
if "7:42 v" not in relay or "user_P user_y" not in relay:
    raise ValueError("missing wrong-domain explanation")

def variant(tag, text, code, expected):
    path = Path(tag + ".forms")
    path.write_text(text)
    out = check(code, path, tag)
    print(out)
    if expected not in out or check(code, "read", tag) != out:
        raise ValueError((tag, expected))


source = Path("Relay.forms").read_text()
variant("Unknown", source.replace("f v)", "f lost)"), 1, "7:42 lost")
variant("Short", source.replace("f v)", "f)"), 1, "7:26 along")
variant("Fixed", source.replace("e u)", "e v)").replace("f v)", "f q)"), 0, "accepted")

Path("relay/Relay.forms").write_text(source.replace("f v)", "f q)"))
if "stale capture" not in check(2, "read", "relay"):
    raise ValueError("stale session exposed an unrelated site")

variant("Other", source.replace("f v)", "f q)"), 0, "accepted")
variant("Right", source.replace("e u)", "e v)").replace("f v)", "f p)"), 0, "accepted")
if "expected v, found u" not in check(1, "watch", "Fixed", "Other", "3.6"):
    raise ValueError("same-type change went unnoticed")
if "kept v" not in check(0, "watch", "Fixed", "Right", "3.6"):
    raise ValueError("unrelated edit should retain the selected witness")

signature = check(0, "signature", "failure", "ind")
if ("Expr.recOn" not in signature or signature.count("{V : Type}") != 2
        or "Starter.Word" in signature or "user_structural" in signature):
    raise ValueError("lost recursor or displayed an unrelated entry")
if "not a library alias" not in check(2, "signature", "failure", "op"):
    raise ValueError("local case mistaken for a library name")
if "SquareKit.Author.along" not in check(0, "signature", "Fixed", "along"):
    raise ValueError("ordinary use was not recognized")

variant("Renamed", source.replace("f v)", "f q)").replace("(u (P x))", "(a (P x))").replace("e u)", "e a)"), 0, "accepted")
if "changed statement" not in check(2, "watch", "Fixed", "Renamed", "3.6"):
    raise ValueError("different scope silently reused")
if "two successful captures" not in check(2, "watch", "Fixed", "failure", "3.6"):
    raise ValueError("accepted a failed build for comparison")
