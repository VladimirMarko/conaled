#!/usr/bin/env python3
"""Replay the independent author's unchanged positive and rejected fixtures."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FROZEN = "6c4915ba60ab3de2b8ee1fdf9ad2bcbed8c0237c"
FROZEN_FRONTEND = "9337283e0279129e801483ffdbe4624e3ee6faae177fad34f541983c7dd7ec76"
ORIGINAL = {
    "Audit.lean": "b3970c06f91c5de2f499e58c45ae130f57a02e2ee597df3918ae5f2fa7e24c49",
    "Baseline.lean": "df5ff5a7f85944bd2b5ffae285a479285c7a2d4dad6cae06d5c912d4a76f217c",
    "BaselineStronger.lean": "9a37deb76f65a1b27bee3e0fe928b984ad9234dea71a47e9d52de4b590b10140",
    "CallerComposition.lean": "49fdbc1d176cf4a7615029e2ba710e4aba1c106ccb99cf8072d0f43c8a7a2fba",
    "CallerConsumer.lean": "8cb871490420269bac70e7c0554a29cca0ca6b39bbecc5f98eff7bae4d0e31f6",
    "CallerProvider.lean": "4816ba332938fa1d647eeee3a4f1e747154d1e5e12ab08e2626bd9951d3f1290",
    "CandidateClosure.lean": "981e4a801018cc9d282cc1084d7b43eb83b9d6dd5b2ec300ebd5baee7dc7d1d5",
    "CandidateComposition.lean": "37fd976d4663767dec3fbdd57b2226cdf92366d1ec8cf7ede7e4ee887da11ca2",
    "CandidateDependent.lean": "922d5b90d34cc5fa0aeb61a60488eb48d40c09b622cb89937876eb5aa7fe0f8b",
    "CandidateStronger.lean": "4d9d6867261f2a701b3932b1242dd0de8756f58f37eb35953f5bbdb6387a9c45",
}
EXPECTED = {
    "Baseline.lean": ["27", "9", "27", "9", "(0, 16)", "(0, 16)", "27", "11", "27", "11"],
    "CandidateClosure.lean": ["27", "9"],
    "CandidateDependent.lean": ["(0, 16)"],
    "CandidateComposition.lean": ["27", "11"],
}


def main():
    art = Path(sys.argv[1]).resolve()
    art.mkdir()
    build = art / "build"
    build.mkdir()
    hashes = {name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
              for name in ORIGINAL}
    assert hashes == ORIGINAL, "Independent author sources changed"
    frontend = ROOT / "SquareKit/ObservationFrontend.lean"
    receipt = dict(frozen_interface=FROZEN, frozen_frontend_sha256=FROZEN_FRONTEND, sources=hashes,
                   frontend_sha256=hashlib.sha256(frontend.read_bytes()).hexdigest())
    receipt["frontend_identical_to_frozen"] = receipt["frontend_sha256"] == FROZEN_FRONTEND
    receipt["dependencies"] = {
        name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        for name in ("Squares.lean", "SquareKit/ExecutableRealization.lean",
                     "lean-toolchain", "lake-manifest.json", "flake.lock")
    }
    (art / "inputs.json").write_text(json.dumps(receipt, indent=2) + "\n")
    env = dict(os.environ)
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    env["LEAN_PATH"] = str(build) + os.pathsep + lean_path
    records = []
    files = ["Squares.lean", "SquareKit/ExecutableRealization.lean",
             "SquareKit/ObservationFrontend.lean", "CallerProvider.lean",
             "CallerConsumer.lean", "CallerComposition.lean", "Baseline.lean",
             "CandidateClosure.lean", "CandidateDependent.lean",
             "CandidateComposition.lean", "Audit.lean",
             "BaselineStronger.lean", "CandidateStronger.lean"]
    for name in files:
        source = HERE / name if name in ORIGINAL else ROOT / name
        output = (build / name).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        command = ["lean", "-EhasSorry", "-R", str(HERE if name in ORIGINAL else ROOT),
                   "-o", str(output), str(source)]
        start = time.monotonic()
        result = subprocess.run(command, cwd=ROOT, env=env, text=True, capture_output=True)
        text = result.stdout + result.stderr
        (art / (Path(name).stem + ".log")).write_text(text)
        records.append(dict(source=name, command=command, exit=result.returncode,
                            seconds=time.monotonic() - start))
        (art / "commands.json").write_text(json.dumps(records, indent=2) + "\n")
        if name.endswith("Stronger.lean"):
            assert result.returncode != 0, (name, text)
            if name.startswith("Candidate"):
                assert "observation: missing executable capability" in text
                assert "Classical.choice" in text
            else:
                assert "noncomputable" in text
        else:
            assert result.returncode == 0, (name, text)
            if name in EXPECTED:
                assert text.splitlines()[:len(EXPECTED[name])] == EXPECTED[name], text
            if name == "Audit.lean":
                assert "Audited 116 IndependentCaller declarations" in text, text
    assert all(hashlib.sha256((HERE / n).read_bytes()).hexdigest() == h
               for n, h in hashes.items())
    assert hashlib.sha256(frontend.read_bytes()).hexdigest() == receipt["frontend_sha256"]
    assert all(hashlib.sha256((ROOT / n).read_bytes()).hexdigest() == h
               for n, h in receipt["dependencies"].items())
    (art / "PASS").write_text("Unchanged author files: baseline/candidate values, 116-declaration audit, both stronger rejections.\n")
    print("PASS:", art)


if __name__ == "__main__":
    main()
