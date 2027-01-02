#!/usr/bin/env python3
"""Choose a group of order 2, 4, ..., 2048 at random, every isomorphism type with the same probability."""
import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from random import Random, SystemRandom

sys.dont_write_bytecode = True
from engine.sampler import chooser, sample, text
from engine.setup import ROOT


def build(order, count=1, seed=None, min_layers=1, per_profile=None):
    """Return the text of a self-contained GAP file."""
    table = chooser(order.bit_length()-1, min_layers)
    if not table.total:
        sys.exit(f"There is no group of order {order} with at least {min_layers} layers.")
    rng = SystemRandom() if seed is None else Random(seed)
    if per_profile:
        head = f"# Test sample: {per_profile} groups for each profile. Not uniform over all groups."
        chosen = [p for p in table.items for _ in range(per_profile)]
    else:
        head = f"# Chosen uniformly from {table.total} isomorphism types."
        chosen = (table.draw(rng) for _ in range(count))
    rows = [text(sample(p, rng)) for p in chosen]
    return "\n".join([head, f"RandomGroupOrder := {order};;", (ROOT/"gap"/"groups.g").read_text(encoding="ascii"),
                      "RandomGroupData := [", ",\n".join(rows), "];;",
                      "RandomGroup := i -> RandomGroupFromRow(RandomGroupData[i]);;", "G := RandomGroup(1);;", ""])


def check(content):
    """Recompute confluence, order and layers in GAP. Every GAP process gets its own temporary folder."""
    gap = shutil.which(os.environ.get("GAP", "gap"))
    if not gap:
        sys.exit("--check needs GAP. Put gap on the search path or set GAP to its name.")
    with tempfile.TemporaryDirectory() as folder:
        file = Path(folder)/"groups.g"
        file.write_bytes(content.encode("ascii"))
        done = subprocess.run([gap, "-q", "-b", "-T", "--quitonbreak", str(file), str(ROOT/"gap"/"check.g")],
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              env={**os.environ, "TMPDIR": folder})
    lines = done.stdout.decode(errors="replace").splitlines()
    if done.returncode or not lines or not lines[-1].startswith("OK "):
        sys.exit("GAP check failed:\n"+"\n".join(lines[-15:]))
    print("GAP check:", lines[-1], file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, help="a power of two from 2 to 2048")
    parser.add_argument("--count", type=int, default=1, metavar="K", help="number of independent groups (default 1)")
    parser.add_argument("--seed", type=int, help="repeatable choice instead of system randomness")
    parser.add_argument("--min-layers", type=int, default=1, metavar="L",
                        help="only groups with at least L layers of the lower exponent-2 central series")
    parser.add_argument("--out", metavar="FILE", help="write to this file instead of the screen")
    parser.add_argument("--check", action="store_true", help="verify the groups in GAP before writing them")
    parser.add_argument("--per-profile", type=int, metavar="K", help="test sample: K groups for every profile")
    args = parser.parse_args()
    if args.order not in [1 << n for n in range(1, 12)]:
        parser.error("the order must be a power of two from 2 to 2048")
    if args.count < 1 or args.min_layers < 1 or (args.per_profile is not None and args.per_profile < 1):
        parser.error("numbers must be positive")
    content = build(args.order, args.count, args.seed, args.min_layers, args.per_profile)
    if args.check:
        check(content)
    if args.out:
        Path(args.out).write_bytes(content.encode("ascii"))
    else:
        sys.stdout.buffer.write(content.encode("ascii"))


if __name__ == "__main__":
    main()
