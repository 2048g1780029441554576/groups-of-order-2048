#!/usr/bin/env python3
"""Test the sampler against the SmallGroups library. Needs GAP with SmallGrp and SciPy.

  python3 tests/test_distribution.py chi2 7 --seed 1      Pearson test, all groups of order 2^7
  python3 tests/test_distribution.py chi2 8 --min-layers 4
  python3 tests/test_distribution.py exact 8              class numbers from four layers on: each ID exactly once
"""
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from random import Random

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from engine.many_layers import leaf
from engine.sampler import chooser, counts, sample, text
from engine.setup import ROOT


def gap(program):
    """Run GAP in its own temporary folder and return the lines that start with 'ID '."""
    with tempfile.TemporaryDirectory() as folder:
        file = Path(folder)/"test.g"
        file.write_bytes(program.encode("ascii"))
        run = subprocess.run([shutil.which(os.environ.get("GAP", "gap")) or "gap", "-q", "-b", "-T", "--quitonbreak",
                              str(file)], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                             env={**os.environ, "TMPDIR": folder}, check=True)
    out = run.stdout.decode("ascii").replace("\r", "").replace("\\\n", "").replace("\n  ", "")
    result = []
    for line in out.splitlines():
        if line.startswith("ID "):
            _, number, sizes = line.split(" ", 2)
            s = json.loads(sizes)
            result.append((int(number), tuple((a//b).bit_length()-1 for a, b in zip(s, s[1:]))))
    return result


def library(n, min_layers):
    """All IDs of order 2^n with their profiles."""
    ids = dict(gap(f"""for i in [1..NumberSmallGroups({1 << n})] do
  Print("ID ",i," ",List(PCentralSeries(SmallGroup({1 << n},i),2),Size),"\\n"); od; QUIT;\n"""))
    assert Counter(ids.values()) == counts(n), "numbers of classes differ from the library"
    return {i: p for i, p in ids.items() if len(p) >= min_layers}


def identify(n, rows, jobs):
    """ID and profile of each row."""
    code = (ROOT/"gap"/"groups.g").read_text(encoding="ascii")

    def one(part):
        return gap(code+"rows := [\n"+",\n".join(part)+"];;\n"+f"""for r in rows do g := RandomGroupFromRow(r); id := IdGroup(g);
  if id[1]<>{1 << n} then Error("order"); fi;
  Print("ID ",id[2]," ",List(PCentralSeries(g,2),Size),"\\n"); od; QUIT;\n""")
    parts = [rows[i::jobs] for i in range(jobs) if rows[i::jobs]]
    out = [None]*len(rows)
    with ThreadPoolExecutor(jobs) as pool:
        for i, part in enumerate(pool.map(one, parts)):
            out[i::jobs] = part
    return out


def chi2_test(n, args):
    from scipy.stats import chi2
    ids = library(n, args.min_layers)
    rng, table, seen = Random(args.seed), chooser(n, args.min_layers), Counter()
    for _ in range(args.draws*len(ids)):
        p = table.draw(rng)
        seen[text(sample(p, rng)), p] += 1
    hit = Counter()
    for (i, p), ((_, want), number) in zip(identify(n, [r for r, _ in seen], args.jobs), seen.items()):
        assert p == want == ids[i], "wrong profile"
        hit[i] += number
    c = [hit[i] for i in ids]
    x = sum((v-args.draws)**2 for v in c)/args.draws
    p = chi2.sf(x, len(c)-1) if len(c) > 1 else 1.0
    print(f"order {1 << n}, {len(ids)} groups, {sum(c)} draws, seed {args.seed}: {min(c)} to {max(c)} per group, "
          f"chi2 = {x:.3f}, p = {p:.4f}")
    return min(c) > 0 and p >= 0.01


def exact_test(n, args):
    ids = library(n, 4)
    want = [(p, i) for p, v in counts(n).items() if len(p) > 3 for i in range(v)]
    found = identify(n, [text(leaf(p, i)) for p, i in want], args.jobs)
    good = all(ids.get(i) == p == q for (i, p), (q, _) in zip(found, want))
    good = good and sorted(i for i, _ in found) == sorted(ids)
    print(f"order {1 << n}: {len(want)} class numbers, {len({i for i, _ in found})} different IDs of {len(ids)}")
    return good


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("test", choices=["chi2", "exact"])
    parser.add_argument("n", type=int, help="logarithm of the order, at most 8")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--draws", type=int, default=24, help="draws per group")
    parser.add_argument("--min-layers", type=int, default=1)
    parser.add_argument("-j", "--jobs", type=int, default=2)
    args = parser.parse_args()
    good = (chi2_test if args.test == "chi2" else exact_test)(args.n, args)
    print("PASSED" if good else "FAILED")
    sys.exit(not good)


if __name__ == "__main__":
    main()
