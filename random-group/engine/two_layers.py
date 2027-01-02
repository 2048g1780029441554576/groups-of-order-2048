"""Uniform sampling of isomorphism classes with two layers, profile [d,e]."""
from bisect import bisect_right
from functools import cache
from itertools import combinations
from math import prod
from . import gf2 as b


def check(ok, *msg):
    if not ok:
        raise ArithmeticError(*msg)


def div(x, y):
    q, r = divmod(x, y)
    check(r == 0, x, y)
    return q


class Choice:
    """Choose an item with probability proportional to an exact integer weight."""

    def __init__(self, pairs):
        self.items, self.ends, self.total = [], [], 0
        for item, weight in pairs:
            check(isinstance(weight, int) and weight >= 0)
            if weight:
                self.total += weight
                self.ends.append(self.total)
                self.items.append(item)

    def draw(self, rng):
        return self.items[bisect_right(self.ends, rng.randrange(self.total))]


@cache
def targets(e):
    return [(t, b.centralizer(t)) for t in b.types(e)]


def embeddings(shapes, t):
    """Longest cyclic summands first. Injectivity on the socle is enough."""
    num = 1
    for f, lengths in t:
        sh = shapes.get(f, ())
        q = 1 << (f.bit_length() - 1)
        for j, m in enumerate(lengths):
            if m > len(sh) or sh[m-1] <= j:
                return 0
            num *= q**sum(sh[:m-1]) * (q**sh[m-1] - q**j)
    return num


@cache
def row(d, max_e):
    """One pass over the classes of GL(d,2). Counts by embeddings are checked against Birkhoff."""
    gl = prod((1 << d) - (1 << i) for i in range(d))
    bins = {e: [] for e in range(1, max_e+1)}
    mass = 0
    for t in b.types(d):
        size = div(gl, b.centralizer(t))
        mass += size
        mat = b.symmetric(b.companion_matrix(t))
        shapes = {f: b.shape(mat, f, max_e) for f in b.irreducibles(max_e)}
        # Second count: convolution of the Birkhoff polynomials.
        ref = [1] + [0] * max_e
        for f, sh in shapes.items():
            if sh:
                coeff = b.primary(sh, f.bit_length()-1, max_e)
                ref = [sum(coeff[k]*ref[i-k] for k in range(i+1))
                       for i in range(max_e+1)]
        for e, entries in bins.items():
            h = Choice((u, div(embeddings(shapes, u), aut)) for u, aut in targets(e))
            check(h.total == ref[e], d, e, t, h.total, ref[e])
            if h.total:
                entries.append(((t, h), size*h.total))
    check(mass == gl, d)
    buckets = {e: Choice(entries) for e, entries in bins.items()}
    return {e: (div(w.total, gl), w) for e, w in buckets.items()}


def profiles(n, only_d=None):
    if n < 2:
        raise ValueError("two layers need n >= 2")
    return Choice(((d, bucket), count) for d in range(1, n)
                if (only_d is None or d == only_d) and n-d <= d*(d+1)//2
                for count, bucket in [row(d, n-d)[n-d]])


def kernel(cols):
    pivots, out = {}, []
    for i, v in enumerate(cols):
        x = 1 << i
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v, x
                break
            w, y = pivots[j]
            v ^= w
            x ^= y
        else:
            out.append(x)
    return tuple(out)


@cache
def annihilator(mat, f, m):
    a = p = b.evaluate(f, mat)
    for _ in range(m-1):
        p = b.compose(a, p)
    return kernel(p)


@cache
def action(t):
    return b.symmetric(b.companion_matrix(t))


def subspace(mat, typ, rng):
    """Uniform injective module map, by rejection in each primary part."""
    forms = []
    for f, lengths in typ:
        deg = f.bit_length()-1
        blocks = [(annihilator(mat, f, m), deg*m) for m in lengths]
        while True:
            image = []
            for ann, length in blocks:
                x = b.act(ann, rng.getrandbits(len(ann)))
                for _ in range(length):
                    image.append(x)
                    x = b.act(mat, x)
            if b.rank(image) == len(image):
                forms.extend(image)
                break
    check(b.rank(forms + list(b.compose(mat, forms))) == b.rank(forms) == len(forms))
    return forms


def sample(table, rng):
    d, classes = table.draw(rng)
    t, fixed = classes.draw(rng)
    typ = fixed.draw(rng)
    forms = subspace(action(t), typ, rng)
    return d, forms


def pc(d, forms):
    """Words of the powers x_i^2 and then of the commutators [x_j,x_i], i<j."""
    e = len(forms)
    rel = [sum(((v >> i) & 1) << j for j, v in enumerate(forms))
           for i in range(d*(d+1)//2)]
    check(b.rank(rel) == e)
    return rel
