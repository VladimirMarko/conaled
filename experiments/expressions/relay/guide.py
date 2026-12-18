"""Recognize two order laws in the installed provider by typed application."""
import subprocess
from pathlib import Path


def select(name):
    hits = []
    for value in ["a ++ b", "b ++ a"]:
        query = f"""import Parts
open Segment Shelf
theorem recognized (s a b : Word) :
    {name} s (mark s a) (mark s b) = mark s ({value}) := {name}_mark s a b
"""
        result = subprocess.run(["lean", "-j1", "-EhasSorry", "--stdin"], input=query,
                                capture_output=True, text=True)
        if not result.returncode:
            hits.append(value)
    if len(hits) != 1:
        raise ValueError("no unique recognized proof for " + name)
    return hits[0]


def lines(alias, order):
    roles = "first second" if order == "a ++ b" else "second first"
    example = "01" if order == "a ++ b" else "10"
    return (f"{alias} (s : Word) ({roles} : Part s) : Part s",
            f"{alias} s a b represents {order} projected into s.",
            f"{alias} s (mark s a) (mark s b) = mark s ({order})",
            f"{alias} in window 010 on projected words 0 and 1 returns the part {example}.")


if __name__ == "__main__":
    aids = [lines(alias, select(provider))
            for alias, provider in [("lower", "alpha"), ("upper", "beta")]]
    for name, pair in zip(["names", "text", "equation", "sample"], zip(*aids)):
        Path(name).write_text("\n".join(pair) + "\n")
    try:
        select("frame")
    except ValueError:
        print("frame outside recognized fragment")
    else:
        raise AssertionError("unsupported query succeeded")
