# Computing the number without Lean

This program recomputes the number of groups of order 2048 from scratch in about
**24 seconds on a single thread**. It needs only a C++ compiler and Python. It uses
no GAP, no SmallGroups library and no stored intermediate data.

It is a computation, **not a proof**. The proof is the Lean project.

```sh
python3 run.py -j 8                  # order 2048
python3 run.py -j 8 --check --cross  # also the orders 2 to 1024, and a second method
```

* Short explanation: [English](../docs/en/Recomputing_2048_EN.pdf), [Deutsch](../docs/de/Nachrechnen_2048_DE.pdf) (3 pages each)
* Technical description: [`METHODS.md`](METHODS.md)
* Raw timings: [`measurements.csv`](measurements.csv)

## Cost compared with the Lean proof

| | This program | Lean proof |
|---|---|---|
| Work | about 24 thread seconds | about 1,700 thread hours to build, about 1,500 more for the second check |
| Elapsed time | 23.9 s with 1 thread, 7.0 s with 4, 4.7 s with 16 | about 4.5 days with 16 threads (estimate) |
| Memory | up to about 1 GB in total | mostly up to 2.5 GB per module, a few close to 5 GB |
| Disk | a few MB | about 250 GB |
| What you have to trust | this program, the mathematics behind it, compiler and hardware | Lean's kernel and the half page in `Challenge.lean` |

The factor is roughly 250,000. Lean does not just repeat this computation. It has to
justify every step, including that no group is missing and none is counted twice.

The times are medians of three fresh runs on one PC (Ryzen 9 7945HX, GCC 15.2,
Python 3.14) and include compilation. Without compilation, 16 threads need 1.8 s.

## Requirements

Linux, Python 3.11 or later, GNU time (`/usr/bin/time`) and g++ with C++20 and OpenMP.
Use a fresh copy of this directory for each new computation. An interrupted run
continues with the same command.

## Checks

* Every run generates 167,968 building blocks (groups with two layers) and checks by a
  separate count that none is missing. A second program (not included) that generates them in a
  different way gave the same number of blocks and the same symmetry orders.
* `checks.csv` holds known numbers for every profile. It is read only after counting.
  For order 2048 they agree with the values proved in Lean.
* `--check` counts the orders 2 to 1024 with the same program. The totals are the
  published ones, for example 49,487,367,289 for order 1024.
* `--cross` counts 45 longer profiles (from all orders up to 2048) by a second method.
  Both methods share the building blocks and some code.

The program was written by AI systems under human direction. No mathematician has
reviewed it. Some comments and names in the code are German.
