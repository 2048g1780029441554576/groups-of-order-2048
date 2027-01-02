"""Choose a profile by its exact number of classes, then a class of this profile."""
from functools import lru_cache
from . import many_layers, three_layers
from .setup import TABLES
from .two_layers import Choice, check, pc, profiles, sample as sample_two


def read_counts(path):
    """Read a table 'profile;classes'."""
    out = {}
    for line in path.read_text().splitlines()[1:]:
        p, v = line.split(";")
        out[tuple(map(int, p.split(",")))] = int(v)
    return out


@lru_cache(maxsize=None)
def counts(n):
    """Number of classes of each profile of order 2^n, from tables/class_counts.csv."""
    return {p: v for p, v in read_counts(TABLES/"class_counts.csv").items() if sum(p) == n}


@lru_cache(maxsize=None)
def two_layers(n, d):
    return profiles(n, d)


def sample(profile, rng):
    """Presentation data of a uniformly chosen class with this profile."""
    weight = counts(sum(profile))[profile]
    if len(profile) > 3:
        check(many_layers.count(profile) == weight)
        return many_layers.sample(profile, rng)
    if len(profile) == 3:
        check(three_layers.choices(*profile).total == weight)
        return three_layers.sample(profile, rng)
    d, forms = profile[0], []
    if len(profile) == 2:
        table = two_layers(sum(profile), d)
        check(table.total == weight)
        d, forms = sample_two(table, rng)
    return [d, len(forms), pc(d, forms)]


def chooser(n, min_layers=1):
    return Choice((p, v) for p, v in counts(n).items() if len(p) >= min_layers)


def text(row):
    return str(row).replace(" ", "")
