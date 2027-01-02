# Computing the number without Lean

This program recomputes the number of groups of order 2048 from scratch in about
**24 seconds on a single thread**. It needs only a C++ compiler and Python. It uses
no GAP, no SmallGroups library and no stored intermediate data.

It is a computation, **not a proof**. The proof is the Lean project.

## Run it

You need two free programs: **Python 3** and the C++ compiler **g++**.

**Windows** (in PowerShell). Install both once, then open a new window:

```powershell
winget install Python.Python.3.12
winget install BrechtSanders.WinLibs.POSIX.UCRT
```

**Linux** (Ubuntu or Debian):

```sh
sudo apt install python3 g++
```

Then download this repository (green button *Code*, *Download ZIP*), unpack it, open a
terminal in the folder `computation` and type

```sh
python3 run.py        # on Windows: python run.py
```

After some seconds it prints the number of groups. Every run starts from nothing, so
you can repeat it as often as you like.

| Option | Meaning |
|---|---|
| `-j 4` | use 4 threads (default: up to 8) |
| `--check` | also count the orders 2 to 1024 |
| `--cross` | count the longer profiles by a second method as well |

**Without installing anything:** GitHub runs the program after changes to it. The
results are under [Actions](https://github.com/2048g1780029441554576/groups-of-order-2048/actions/workflows/check.yml).

## How much work is it?

| | This program | Lean proof |
|---|---|---|
| Computing time | about 24 seconds on one thread | about 1,700 hours on one thread |
| Disk space | a few MB | about 250 GB |
| You have to trust | this program and the mathematics behind it | Lean and the half page in `Challenge.lean` |

The proof takes about 250,000 times as long. Lean has to justify every step, including
that no group is missing and none is counted twice. This program only counts.

With 4 threads it takes 7 seconds, with 16 threads 4.7 seconds (median of three runs on a
Ryzen 9 7945HX under Linux, including compilation, see [`measurements.csv`](measurements.csv)).

## Is the result right?

* All 109 partial results for order 2048 agree with the values proved in Lean.
* The same program gives the known numbers for the orders 2 to 1024.
* The known numbers are in `checks.csv`. The program reads them only after counting.
* Every run checks that none of the 167,968 building blocks is missing.

The program was written by AI systems under human direction. No mathematician has
reviewed it. Some comments in the code are German.

## Read more

* How it works, 3 pages: [English](../docs/en/Recomputing_2048_EN.pdf), [Deutsch](../docs/de/Nachrechnen_2048_DE.pdf)
* Technical details for experts: [`METHODS.md`](METHODS.md)
