"""Compare the output for fixed seeds with stored checksums. Needs neither GAP nor SciPy.

python3 tests/test_reference.py           compare
python3 tests/test_reference.py --write   write tests/reference.csv again
"""
from hashlib import sha256
from pathlib import Path
import subprocess, sys

HERE = Path(__file__).resolve().parent
REFERENCE = HERE / "reference.csv"


def digest(order):
    """One group for every list of layer dimensions of this order, seed = order."""
    command = [sys.executable, str(HERE.parent / "random_group.py"), str(order), "--per-profile", "1", "--seed", str(order)]
    text = subprocess.run(command, check=True, stdout=subprocess.PIPE).stdout.replace(b"\r\n", b"\n")
    return sha256(text).hexdigest()


def main():
    rows = [(2**n, digest(2**n)) for n in range(1, 12)]
    if "--write" in sys.argv:
        REFERENCE.write_text("order;sha256\n" + "".join(f"{o};{h}\n" for o, h in rows))
        return
    expected = dict(line.split(";") for line in REFERENCE.read_text().splitlines()[1:])
    bad = [o for o, h in rows if expected[str(o)] != h]
    print("different output for orders", bad) if bad else print("all", len(rows), "orders agree with the reference")
    sys.exit(bool(bad))


main()
