"""Driver fault-injection checks; outputs are synthetic, never timing evidence."""
import json
from pathlib import Path
import sys
import tempfile
import time
from unittest.mock import patch

sys.path.insert(0, str(Path.cwd() / "experiments/realization-costs"))
import secondary as s

block = dict(id="fixture", section="representations", family="stack",
             arms=["direct", "erased"], n=1, shape=0, expensive=False,
             big=False, setup=1, apps=2, offset=10)
pilots = [dict(arm=a, output={"setup_ns": 1_000_000, "apply_ns": 200_000_000})
          for a in block["arms"] for _ in range(3)]
assert s.next_counts(block, pilots)["setup"] == 10
assert s.next_counts(block, pilots)["apps"] == 2
pilots[0]["invalid"] = "timeout"
assert s.next_counts(block, pilots) == block

with tempfile.TemporaryDirectory(dir="/tmp/opencode", prefix="795-driver-check-") as tmp:
    out = Path(tmp) / "campaign"
    calls = []
    active = None

    def fake(cmd):
        arm = cmd[7]
        calls.append(arm)
        if len(calls) == 1:
            active.deadline = 0  # force a between-process checkpoint
        if arm == "erased":
            return -9, "", "synthetic timeout", True
        data = dict(setup_ns=20_000_000, apply_ns=20_000_000,
                    result=[8, 99], listing=["SND", "INC"], checksum=201)
        return 0, json.dumps(data), "", False

    with patch.object(s, "selected", return_value=[block]), \
         patch.object(s.common, "host", return_value={"fixture": True}), \
         patch.object(s.common, "isolated_process", side_effect=fake):
        active = s.Campaign(Path(tmp), out, {"fixture": True}, "representations",
                            "measure", "SYNTHETIC NONMEASUREMENT CHECK", 900)
        active.execute()
        assert len(calls) == 1
        active = s.Campaign(Path(tmp), out, {"fixture": True}, "representations",
                            "measure", "SYNTHETIC RESUME CHECK", 900)
        active.execute()
        assert calls.count("direct") == 14, calls
        assert calls.count("erased") == 1, calls
        records = [json.loads(x) for x in (out/"samples.jsonl").read_text().splitlines()]
        assert len(records) == 28
        assert sum("unavailable" in x for x in records) == 13
        assert json.loads((out/"ratios.json").read_text()) == []
        active = s.Campaign(Path(tmp), out, {"fixture": True}, "representations",
                            "measure", "SYNTHETIC NO-DUPLICATION CHECK", 900)
        active.execute()
        assert len(calls) == 15
        assert len((out/"samples.jsonl").read_text().splitlines()) == 28
print("PASS: balanced batching, phase ceiling, failure skip, resume, no duplicate samples")
