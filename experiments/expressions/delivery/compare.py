"""Check guarded installations and source costs against independent formulas."""
from pathlib import Path
import runpy
import sys

out = Path(sys.argv[1])
base = Path(__file__).resolve().parent.parent / "codata"
driver = runpy.run_path(str(base / "check.py"))
driver["check"](out, "Generate", "Evaluate.lean", lambda n: (n // 2, (n + 1) // 2), out)
driver["check"](out, "Grow", "Double.lean", driver["growth"], out)
