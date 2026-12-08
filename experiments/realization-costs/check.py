"""Clocks-disabled native correctness and counter-instrument calibration."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path.cwd() / "experiments/realization-costs"))
import design
import run as common
import secondary

art = Path(sys.argv[1]).resolve()
outdir = Path(sys.argv[2]).resolve()
outdir.mkdir()
results = []
for initial in design.blocks():
    # Large algorithm cells are checked in their bounded measurement process.
    # Retain complete full-sort observations here, including n=4096.
    if initial["family"] == "selection" and initial["n"] > 256:
        continue
    block = dict(initial)
    block["apps"] = 3 if block["n"] <= 256 else 1
    if block["family"] != "reuse":
        block["setup"] = 2
    for arm in block["arms"]:
        name = f"{block['id']}-{arm}"
        cmd = secondary.command(art, block, arm, "check")
        try:
            text = common.run(outdir, name, cmd, timeout=120)
            output = json.loads(text)
            common.validate(design.cell(block, arm), output, apps=block["apps"],
                            offset=block["offset"])
            results.append({"name": name, "status": "ok", "output": output})
        except Exception as error:
            results.append({"name": name, "status": "failed", "error": str(error)})
        common.save(outdir / "checks.json", results)
for offset in (0, 17):
    block = dict(family="selection", n=16, shape=3, expensive=True, big=True,
                 setup=1, apps=3, offset=offset)
    for arm in design.ARMS["selection"]:
        name = f"decoder-{offset}-{arm}"
        output = json.loads(common.run(outdir, name,
            secondary.command(art, block, arm, "check"), timeout=120))
        common.validate(design.cell(block, arm), output, apps=3, offset=offset)
        results.append({"name": name, "status": "ok", "output": output})
controls = {}
for n in (0, 1, 10000):
    controls[n] = []
    for rep in range(3):
        output = json.loads(common.run(outdir, f"counter-{n}-{rep}",
            [str(art/"run"), "allocation-control", "control", str(n)], timeout=120))
        assert output["checksum"] == 17*n+n*(n-1)//2
        controls[n].append(output)
assert min(x["small_allocations"] for x in controls[10000]) > \
       max(x["small_allocations"] for x in controls[0])
common.save(outdir / "counter-calibration.json", {
    "purpose": "instrument sanity check, not arm-comparison or timing data",
    "observations": controls})
common.save(outdir / "checks.json", results)
if any(r["status"] != "ok" for r in results):
    raise RuntimeError("native correctness attempts failed; see checks.json")
print(f"PASS {len(results)} clock-disabled contract cases and counter instrument controls")
