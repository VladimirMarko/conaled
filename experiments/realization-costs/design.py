#!/usr/bin/env python3
"""Prospective blocked #795 inventory; no benchmark execution or sample selection."""
import json

ARMS = {
    "stack": ("direct", "erased", "indexed", "original"),
    "capture": ("direct", "erased", "indexed"),
    "composition": ("direct", "erased", "indexed"),
    "carriers": ("old", "new"),
    "selection": ("direct", "erased", "indexed", "select", "cached"),
    "reuse": ("sort", "select-sort"),
    "components": ("decode", "key"),
}


def blocks():
    result = []

    def add(section, family, n, shape=0, expensive=False, big=False,
            setup=1, apps=1, offset=10):
        result.append(dict(id=f"{family}-{len(result):02d}", section=section,
            family=family, arms=list(ARMS[family]), n=n, shape=shape,
            expensive=bool(expensive), big=bool(big), setup=setup, apps=apps,
            offset=offset))

    for family in ("stack", "composition"):
        for n in (0, 1, 8, 32, 128):
            setup = (100000 if n <= 1 else 10000 if n <= 32 else 1000)
            apps = (1000000 if n <= 1 else 100000 if n <= 32 else 10000)
            if family == "composition":
                setup, apps = 100000, 100000
            add("representations", family, n, setup=setup, apps=apps)
    for family in ("capture", "carriers"):
        for n in (0, 1, 7):
            add("representations", family, n, setup=10000, apps=100000)
    for n in (0, 1):
        add("selection-small", "selection", n, 3, True, True, apps=1000)
    for shape in range(4):
        for expensive in range(2):
            add("selection-small", "selection", 256, shape, expensive,
                (shape % 2) ^ expensive, apps=10)
    for n in (16, 4096, 65536):
        for shape in range(4):
            add("selection-small" if n == 16 else "selection-large",
                "selection", n, shape, shape // 2, shape % 2,
                apps=1000 if n == 16 else 1)
    for i, n in enumerate((16, 256, 4096)):
        for shape in range(4):
            v = (shape + i) % 4
            add("reuse", "reuse", n, shape, v // 2, v % 2,
                setup=(1, 16, 256, 16)[v], apps=10 if n == 16 else 1)
    for expensive in range(2):
        for big in range(2):
            add("components", "components", 4096, 3, expensive, big, apps=10)
    add("components", "components", 65536, 3, True, True, apps=10)
    return result


def cell(block, arm):
    return (block["family"], arm, block["n"], block["shape"],
            block["expensive"], block["big"], block["setup"])


def manifest():
    bs = blocks()
    sections = {}
    for b in bs:
        sections.setdefault(b["section"], {"blocks": 0, "cells": 0})
        sections[b["section"]]["blocks"] += 1
        sections[b["section"]]["cells"] += len(b["arms"])
    return {"protocol": "Protocol-v2.md", "blocks": bs, "sections": sections,
            "cells": sum(len(b["arms"]) for b in bs),
            "scheduled_runtime_processes": 11 * sum(len(b["arms"]) for b in bs)}


if __name__ == "__main__":
    print(json.dumps(manifest(), indent=2))
