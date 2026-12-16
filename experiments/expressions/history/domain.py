"""A domain uses the new later variable. Reject at fresh elaboration."""
from pathlib import Path
import sys
from forms import forms, translate
from omit import show
import assist


out = Path(sys.argv[1])
entries = [e for _, e in forms((out / "original/draft.forms").read_text())]
params = entries[-1][2]
params[0], params[2] = params[2], params[0]
text = "".join(show(e) + "\n" for e in entries)
bad = out / "invalid"
bad.mkdir()
(bad / "draft.forms").write_text(text)
assist.project(bad, "ordinary", translate(text.encode()))
