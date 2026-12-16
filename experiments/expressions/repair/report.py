"""Compare fresh process totals and maximum per-process RSS. See repair.md for boundaries."""
from pathlib import Path
import sys


def output(path):
    return Path(path.read_text().splitlines()[0].split()[-1])


def group(label, files):
    records = []
    for path in sorted(files):
        elapsed, peak = path.read_text().split()
        records.append((float(elapsed), int(peak), path.with_suffix(".olean")))
    size = sum(p.stat().st_size for _, _, p in records if p.exists())
    print(f"{label:30s} {len(records):3d} {sum(t for t, _, _ in records):7.2f}"
          f" {max(m for _, m, _ in records):9d} {size:12d}")


def modules(directory, label, names):
    group(label, [directory / (name + ".cost") for name in names.split()])


def report(joint, renamed, swapped, sensor):
    print("group                            N seconds   max KiB  olean bytes")
    modules(output(joint / "same") / "proof", "prior proof", "Balanced Installed Proof ClosedTable Rows")
    modules(output(joint / "small"), "supplier slice", "Balanced Installed Linear UseLinear1")
    modules(output(joint / "cross"), "cross prerequisites", "Paths ChangedTree ChangedCompare First")
    for mode, run in [("renamed", renamed), ("swapped", swapped)]:
        old = output(joint / mode)
        print(mode)
        group("common installation", [*old.glob("base/*.cost"), *old.glob("live/*.cost"),
                                      *old.glob("base/Examples/*.cost")])
        modules(old / "live", "installed Project alone", "Project")
        modules(old / "proof", "prior infrastructure", "Tree Projection Generate BuildIndex Links Boundary Overlay")
        modules(old / "proof", "fresh capture", "Balanced Installed")
        modules(old / "proof", "fresh closure and comparison", "Proof ClosedTable Rows")
        modules(old / "proof", "fresh source and conclusions", "Hybrid Link Checked")
        modules(run, "repair infrastructure", "Repair Trim Growth Fit Smaller InstallPair Recut")
        modules(run, "second capture", "QuoteBase QuoteLive")
        for label in ("Answer", "Discover", "Whole", "Restricted", "Restored"):
            modules(run, label, label)
        modules(run, "rejoined source and conclusion", "Combined Selections Confirm")
    print("sensor")
    modules(sensor, "infrastructure", "ReadAlarm Count")
    for name in ("base", "relay", "switch", "twice"):
        for item in ("emit", "AuthorFile_Alarm", "Direct", "Fields"):
            group(name + " " + item, (sensor / name).glob("*/" + item + ".cost"))
        modules(sensor, name + " capture", name + "Left " + name + "Right")
    modules(sensor, "proofs and controls", "Sensor Second Removal BoundaryCases")
    for name in ("Policy", "OldRows", "AllRows", "CompareTrees", "FindRows", "PatchRows"):
        modules(sensor, name, name)


if __name__ == "__main__":
    report(*map(Path, sys.argv[1:]))
