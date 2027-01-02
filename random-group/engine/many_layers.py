"""Uniform sampling of isomorphism classes with four or more layers.

The classes of a profile are the leaves of a descendant tree, numbered 0..N-1.
The tables store how many leaves lie below short pieces of the tree. The piece
with the chosen number is rebuilt to get the group.
"""
from array import array
from ast import literal_eval
from bisect import bisect_right
from functools import lru_cache
from itertools import accumulate
from .setup import cache as folder, run
from .two_layers import check

# Columns of an index file, 32 bits each, little-endian.
COLUMNS = ("parent", "orbit", "offset", "length", "leaves")


@lru_cache(maxsize=None)
def pieces(profile):
    data = (folder()/"tables/index"/"_".join(map(str, profile))).read_bytes()
    table = array("I")
    check(table.itemsize == 4)
    table.frombytes(data)
    n = len(table)//len(COLUMNS)
    check(len(table) == n*len(COLUMNS))
    cols = [table[i*n:(i+1)*n] for i in range(len(COLUMNS))]
    return cols, list(accumulate(cols.pop()))


def count(profile):
    return pieces(profile)[1][-1]


@lru_cache(maxsize=100000)
def leaf(profile, index):
    """Class number index of this profile as [layers, powers, commutators]."""
    cols, ends = pieces(profile)
    check(0 <= index < ends[-1])
    i = bisect_right(ends, index)
    d, e, h = profile[:3]
    parent, orbit, offset, length = (c[i] for c in cols)
    rest = index-(ends[i-1] if i else 0)
    row = literal_eval(run("descendants", "sample", d, e, parent, h, orbit, f"t{d}{e}.reps",
                           offset, length, ",".join(map(str, profile)), rest))
    check(tuple(row[0]) == profile)
    return row


def sample(profile, rng):
    return leaf(profile, rng.randrange(count(profile)))
