#!/usr/bin/env python3
"""Recompute all tables from scratch and compare them with the files in tables/.

This is not needed for sampling. The shipped tables are read only at the very end.
"""
import argparse
import os
import shutil
import subprocess
import sys
import time
from array import array
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.dont_write_bytecode = True
from engine import setup, three_layers
from engine.inputs import write_inputs
from engine.sampler import read_counts
from engine.two_layers import check, row

MAX = 11                       # order 2^11 = 2048
# The two largest parents are split into parts. They are independent of each other.
SPLIT = {(6, 3): 8000, (5, 4): 256000}


def pairs(limit):
    """All possible first two layer dimensions with d+e <= limit."""
    return [(d, e) for d in range(1, limit) for e in range(1, min(limit-d, d*(d+1)//2)+1)]


class Build:
    def __init__(self, folder, jobs):
        self.folder, self.jobs, self.start = folder, jobs, time.monotonic()
        self.tables = folder/"tables"
        self.tables.mkdir(parents=True)
        setup.compile_programs(folder/"bin", setup.PROGRAMS, native=True)

    def say(self, *text):
        print(f"[{time.monotonic()-self.start:7.1f} s]", *text, flush=True)

    def program(self, name, *args, threads=1, stdin="", out=None, **extra):
        env = {**os.environ, "OMP_NUM_THREADS": str(threads), **extra}
        run = subprocess.run([str(setup.program(self.folder/"bin", name)), *map(str, args)], cwd=str(self.tables),
                             env=env, input=stdin.encode(), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if run.returncode:
            raise RuntimeError(f"{name} {args} failed with code {run.returncode}:\n"
                               + run.stderr.decode(errors="replace")[-2000:])
        if out:
            (self.tables/out).write_bytes(run.stdout)
        self.say(name, *args[:5], *extra.values(), "finished")
        return run.stdout

    def parallel(self, calls):
        """Independent single-threaded calls, the longest first."""
        with ThreadPoolExecutor(self.jobs) as pool:
            for task in [pool.submit(c) for c in calls]:
                task.result()

    def parents(self):
        """Files p<d><e>: one line for each parent [d,e], e >= 2. Files c<d>: classes of large groups."""
        for d in range(7, 1, -1):
            self.program("parents", d, threads=self.jobs)
            self.program("parents", d, "classes", threads=self.jobs, out=f"c{d}")
        self.kernel = {}
        for d, e in pairs(MAX-2):
            if d > 1 and e > 1:
                with open(self.tables/f"p{d}{e}") as f:
                    self.kernel[d, e] = max(int(line.split(None, 2)[1]) for line in f)

    def three_layers(self):
        """Files line and g<d><e>: fixed point weights."""
        plan = [(d, e, h) for (d, e), t in self.kernel.items() for h in range(2, min(t, MAX-d-e)+1)]
        (self.tables/"coupling_plan").write_bytes("".join(f"{d} {e} {h} -\n" for d, e, h in plan).encode())
        todo = sorted({p[:2] for p in plan}, key=lambda p: -min(p[0], 7)*10-p[1])
        part = {}

        def line(p):
            part[p] = self.program("three_line", stdin="%d %d\n" % p)
        self.parallel([lambda p=p: self.program("three_coupled", out="g%d%d" % p, DIMS="%d%d" % p) for p in todo]
                      + [lambda p=p: line(p) for p in reversed(pairs(MAX-1))])
        (self.tables/"line").write_bytes(b"".join(part[p] for p in pairs(MAX-1)))

    def many_layers(self):
        """Files t<d><e>.reps and index/<profile>: numbers of leaves below pieces of the tree."""
        rows = defaultdict(list)
        self.tree = defaultdict(int)      # also counts three-layer profiles up to 1024
        for d, e in pairs(MAX-2):
            size = 1
            if e > 1:
                with open(self.tables/f"p{d}{e}") as f:
                    size = sum(1 for _ in f)
            step, base, reps = SPLIT.get((d, e), 10**9), 0, []
            for start in range(0, size, step):
                name = f"part{d}{e}.{start}"
                self.program("descendants", "count", d, e, start, start+step, name, threads=self.jobs)
                for line in (self.tables/(name+".sums")).read_text().splitlines():
                    p, v = line.split()
                    self.tree[tuple(map(int, p.split(",")))] += int(v)
                for line in (self.tables/(name+".parts")).read_text().splitlines():
                    p, parent, h, orbit, offset, length, leaves = line.split()
                    p = tuple(map(int, p.split(",")))
                    check(p[:3] == (d, e, int(h)))
                    rows[p].append((int(parent), int(orbit), base+int(offset), int(length), int(leaves)))
                reps.append((self.tables/(name+".reps")).read_bytes())
                base += len(reps[-1])//4
                for end in (".sums", ".parts", ".reps"):
                    (self.tables/(name+end)).unlink()
            if any(p[:2] == (d, e) for p in rows):
                (self.tables/f"t{d}{e}.reps").write_bytes(b"".join(reps))
        (self.tables/"index").mkdir()
        self.many = {}
        for p, lines in rows.items():
            self.many[p] = sum(r[-1] for r in lines)
            check(self.many[p] == self.tree[p], p)
            check(all(0 <= x < 2**32 for r in lines for x in r))
            data = array("I", (r[i] for i in range(5) for r in lines))
            check(data.itemsize == 4)
            (self.tables/"index"/"_".join(map(str, p))).write_bytes(data.tobytes())
        check({p for p in self.tree if len(p) > 3} == set(self.many))

    def counts(self):
        """Number of classes of every profile, from the computed tables only."""
        out = {(n,): 1 for n in range(1, MAX+1)}
        for d in range(1, MAX):
            for e, (number, _) in row(d, min(MAX-d, d*(d+1)//2)).items():
                out[d, e] = number
        setup.use_folder(self.folder)
        for d, e in pairs(MAX-1):
            out[d, e, 1] = three_layers.choices(d, e, 1).total
            if e > 1 and (d, e) in self.kernel:
                for h in range(2, min(self.kernel[d, e], MAX-d-e)+1):
                    out[d, e, h] = three_layers.choices(d, e, h).total
        both = [p for p in self.tree if len(p) == 3]
        for p in both:
            check(out[p] == self.tree[p], p)
        self.say(len(both), "three-layer profiles agree with the count by descendants")
        out.update(self.many)
        return {p: v for p, v in sorted(out.items(), key=lambda x: (sum(x[0]), len(x[0]), x[0])) if v}


def archives(tables):
    """The files needed for sampling, grouped as in tables/."""
    def read(*patterns):
        return {f.relative_to(tables).as_posix(): f.read_bytes() for p in patterns for f in tables.glob(p)}
    return {"parents.tar.xz": read("p[2-7][2-6]", "module"),
            "three_layers.tar.xz": read("line", "g[2-7][2-6]"),
            "many_layers.tar.xz": read("t*.reps", "index/*")}


def counts_text(counts):
    return "profile;classes\n"+"".join(f"{','.join(map(str, p))};{v}\n" for p, v in counts.items())


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 1, help="number of threads")
    parser.add_argument("--work", default=str(setup.ROOT/"build"), metavar="FOLDER", help="must not exist yet")
    parser.add_argument("--keep", action="store_true", help="keep the work folder")
    parser.add_argument("--write", action="store_true", help="store the new tables in tables/ instead of comparing")
    args = parser.parse_args()
    folder = Path(args.work).resolve()
    if folder.exists():
        parser.error(f"{folder} already exists")
    build = Build(folder, max(1, args.jobs))
    write_inputs(build.tables)
    build.say("programs and input files ready")
    build.parents()
    build.three_layers()
    build.many_layers()
    counts = build.counts()
    new = archives(build.tables)

    bad = 0
    if args.write:
        setup.TABLES.mkdir(exist_ok=True)
        for name, files in new.items():
            setup.pack(files, setup.TABLES/name)
        (setup.TABLES/"class_counts.csv").write_bytes(counts_text(counts).encode())
        build.say("tables written")
    else:
        # Only now read the shipped files.
        for name, files in new.items():
            old = setup.unpack(setup.TABLES/name)
            wrong = sorted(x for x in set(old) | set(files) if old.get(x) != files.get(x))
            bad += len(wrong)
            build.say(f"{name}: {len(files)} files, {len(wrong)} differences", *wrong)
        old = read_counts(setup.TABLES/"class_counts.csv")
        wrong = sorted(p for p in set(old) | set(counts) if old.get(p) != counts.get(p))
        bad += len(wrong)
        build.say(f"class_counts.csv: {len(counts)} profiles, {len(wrong)} differences", *wrong)
    for n in range(1, MAX+1):
        print(1 << n, sum(v for p, v in counts.items() if sum(p) == n))
    if not args.keep:
        shutil.rmtree(folder)
    print("DIFFERENCES FOUND" if bad else "OK")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
