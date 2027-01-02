"""Small input files for the C++ programs: conjugacy classes of GL(n,2).

Used by build_tables.py only.
"""
from math import prod
from . import gf2
from .two_layers import check


def rational_form(typ):
    """Block matrix of a class given by irreducible factors and partitions."""
    cols, blocks = [], []
    for f, parts in typ:
        for m in parts:
            p = 1
            for _ in range(m):
                p = gf2.mul(p, f)
            size, off = p.bit_length()-1, len(cols)
            blocks.append((off, size, f))
            cols.extend(1 << (off+i+1) for i in range(size-1))
            cols.append((p ^ (1 << size)) << off)
    return tuple(cols), blocks


def classes(n):
    """Every class as (type, size, centralizer order). The sizes add up to |GL(n,2)|."""
    order = prod(2**n-2**i for i in range(n))
    mass = 0
    for t in gf2.types(n) if n else [()]:
        c = gf2.centralizer(t)
        check(order % c == 0)
        mass += order//c
        yield t, order//c, c
    check(mass == order)


def write_inputs(folder):
    # module: centralizer order and primary decomposition of each class, n <= 7.
    with open(folder/"module", "w", newline="\n") as f:
        for n in range(1, 8):
            for t, _, c in classes(n):
                print(n, c, len(t), *(x for p, parts in t for x in (p, len(parts), *parts)), file=f)
    # gl8: class sizes and matrices, n <= 8.
    with open(folder/"gl8", "w", newline="\n") as f:
        for n in range(9):
            for t, size, _ in classes(n):
                print(n, size, *rational_form(t)[0], file=f)
    # gl10: the same with the matrix packed into one integer, followed by maps that commute
    # with it and merge equivalent blocks, n <= 10.
    with open(folder/"gl10", "w", newline="\n") as f:
        for n in range(11):
            def pack(cols):
                return sum(c << (n*i) for i, c in enumerate(cols))
            for t, size, _ in classes(n):
                matrix, blocks = rational_form(t)
                maps = []
                for i, k, p in blocks:
                    for j, m, q in blocks:
                        if i == j or (k, p) != (m, q):
                            continue
                        a = [1 << r for r in range(n)]
                        for r in range(k):
                            a[i+r] ^= 1 << (j+r)
                        check(gf2.compose(matrix, a) == gf2.compose(a, matrix))
                        maps.append(pack(a))
                print(n, size, pack(matrix), len(maps), *maps, file=f)
