# Random groups of order 2^n, n ≤ 11

This program chooses a group of order 2, 4, 8, …, 2048 at random. Every isomorphism type of the given order has
exactly the same probability. For order 2048 there are 1,780,029,441,554,576 types.

```
python3 random_group.py 2048
```

The result is a self-contained GAP file. GAP is not needed to choose the group.

## Requirements

- Python 3.9 or newer, standard library only
- g++ with C++20 and OpenMP (g++ 10 or newer should do, tested with g++ 15)
- Linux or Windows on x86-64, about 110 MB of free disk space

On Windows use a MinGW-w64 g++ on the search path and write `python` instead of `python3`.
The C++ programs are compiled on the first run. This takes some seconds, later calls take about 0.1 seconds,
in rare cases up to 2 seconds for each group. Programs and unpacked tables are stored in `cache/`, which can be deleted at any time.
Set `RANDOM_GROUP_CACHE` to use another folder and `CXX` to use another compiler.

## Examples

```
python3 random_group.py 2048 --out group.g            # one group, written to a file
python3 random_group.py 256 --count 10 --seed 1       # ten independent groups, repeatable
python3 random_group.py 2048 --min-layers 4           # uniform among the groups with at least 4 layers
python3 random_group.py 2048 --count 5 --check        # verify the groups in GAP first
```

In GAP:

```
gap> Read("group.g");
gap> G;                  # the first group
gap> RandomGroup(2);     # the second one, if --count was larger
```

"Layers" are the factors of the lower exponent-2 central series. 99.7 % of the groups of order 2048 have two layers, so
a typical result is a group of this kind. `--check` recomputes the order and the layers. It needs GAP on the search path, or its name in the variable `GAP`.
`--per-profile K` gives K groups for every possible list of layer dimensions. This is a test sample and not uniform over all groups.

## Accuracy

The choice uses exact integers, no floating point numbers and no rounding. Uniformity is proved in [METHOD.md](METHOD.md).
By default the random bits come from the operating system. With `--seed` they come from Python's generator, which is repeatable but only pseudorandom.
The statement "exactly the same probability" refers to ideal random bits.

What was tested:

- The numbers of classes agree with a separate count for all 303 lists of layer dimensions of the orders 2 to 2048.
- For the orders 16 to 128 (all groups) and 256 (at least four layers) the frequencies were tested with the SmallGroups library.
- For at least four layers and orders up to 256, each class number leads to a different group of the library, and no group is missing.

What was not tested independently:

- Above order 256 single groups were not compared with a library.
- The list of starting groups with two layers comes from a program that the separate count uses too, and for three layers both share
  more code. An error in these parts could affect both numbers in the same way.

See sections 5 and 6 of METHOD.md for the details. The method is limited to n ≤ 11, because the C++ programs use arrays of fixed size.

## Tables

The folder `tables/` contains precomputed partial sums, so that sampling works at once. They can be recomputed from scratch and compared:

```
python3 build_tables.py -j 4
```

This takes about half an hour with 4 threads. The program reads the shipped tables only at the very end.

A quick test compares the output for fixed seeds with stored checksums. It needs neither GAP nor SciPy:

```
python3 tests/test_reference.py
```

The test with the SmallGroups library needs GAP and SciPy:

```
python3 tests/test_distribution.py chi2 7 --seed 1    # order 2^7
python3 tests/test_distribution.py exact 8            # order 2^8, at least four layers
```

## Files

| | |
|---|---|
| `random_group.py` | the program |
| `build_tables.py` | recomputes the tables |
| `engine/` | Python part: two, three and more layers, compilation, tables |
| `src/` | C++ part: `descendants.cpp` (four or more layers), `three_line.cpp`, `three_coupled.cpp`, `parents/` |
| `gap/` | presentation code for the output file, and the check |
| `tables/` | partial sums and `class_counts.csv` with the number of classes for each list of layer dimensions |
