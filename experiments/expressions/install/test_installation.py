"""Independent expectations for this fixed release history."""
from installation import Install, digest

def test_receipts(root):
    project = Install(root)
    a, b = "Provider", "Uses"
    for name in [a, b]:
        project.unit(name, ("import Provider\n" if name == b else "") + f"def {name}Val := 1\n")
    assert project.accepts(b)
    old = project.path(a, "olean").read_bytes()
    project.path(a, "olean").unlink()
    assert not project.accepts(b)
    project.path(a, "olean").write_bytes(old)
    assert project.accepts(b)
    project.path(b, "log").write_bytes(b"stale")
    assert not project.accepts(b)
    project.path(b, "log").write_bytes(b"")
    assert project.accepts(b)
    project.unit(a, "def ProviderVal := 2\n")
    assert not project.accepts(b)
    project.path(a, "olean").write_bytes(old)
    assert not project.accepts(b)
    assert digest(old) != project.record[a]["object"]


def test_installed(out):
    """Try tampering only on a disposable installation with both consumers."""
    import json
    from installation import release, refresh
    records = json.loads((out/"history.json").read_text())
    first, prepend, fill = (records[key]["trace"] for key in ("first","prepend","fill"))
    # Reusing the first answer without updating its support misses this edit.
    assert refresh(first, "extra.clock", fill)[0] != fill
    assert refresh(prepend, "extra.clock", fill)[0] == fill
    engine = Install(out/"control")
    expected, _ = release(engine, "compact", "proof")
    assert expected == records["proof"]["answer"]
    hidden = engine.path("Review", "olean")
    hidden.unlink()
    assert engine.accepts("SelectedPull") and not engine.accepts("CheckPull")
    assert not engine.accepts("InspectPull")
    run = engine.execute("#eval (InstalledPull.result [6,0,1,7], InstalledPull.probe)")
    assert run == expected["run"]
    hidden.write_bytes((out/"fill"/"Review.olean").read_bytes())
    assert not engine.accepts("CheckPull")
    engine.path("SelectedPull", "olean").write_bytes((out/"first"/"SelectedPull.olean").read_bytes())
    assert not engine.accepts("SelectedPull")
    try:
        engine.execute("#eval InstalledPull.result [7]")
    except ValueError as e:
        assert str(e) == "no runnable entry"
    else:
        raise AssertionError("stale executable")
    print("Rejected stale provenance, missing proof and stale entry. Thin run survived missing proof.")


if __name__ == "__main__":
    from pathlib import Path
    import sys

    if not __debug__:
        raise SystemExit("enable assertions")
    directory = Path(sys.argv[1])
    test_receipts(directory/"unit")
    test_installed(directory)
