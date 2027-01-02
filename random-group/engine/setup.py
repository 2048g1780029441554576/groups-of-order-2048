"""Compile the C++ programs and unpack the tables on first use."""
import hashlib
import io
import lzma
import os
import shutil
import subprocess
import sys
import tarfile
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TABLES = ROOT/"tables"
WINDOWS = os.name == "nt"
CXX = os.environ.get("CXX", "g++")
PROGRAMS = {"descendants": "descendants.cpp", "three_line": "three_line.cpp",
            "three_coupled": "three_coupled.cpp", "parents": "parents/orbits.cpp"}


def program(folder, name):
    return Path(folder)/(name+(".exe" if WINDOWS else ""))


def compile_programs(folder, names, native=False):
    """Compile in parallel. native=True uses all instructions of this processor."""
    if not shutil.which(CXX):
        sys.exit("No C++ compiler found. Install g++ (see README.md) or set CXX to its name.")
    folder = Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    flags = ["-std=c++20", "-O2", "-fopenmp", "-fno-strict-aliasing", "-I", str(ROOT/"src")]
    if native:
        flags.append("-march=native")
    if WINDOWS:
        # Static programs need no extra DLLs. All files are written in binary mode.
        # GCC for Windows does not align the stack for AVX, so use unaligned moves.
        flags += ["-static", "-Wl,--stack,67108864", "-include", str(ROOT/"src"/"windows.hpp")]
        if native:
            flags.append("-Wa,-muse-unaligned-vector-move")

    def one(name):
        cmd = [CXX, *flags, str(ROOT/"src"/PROGRAMS[name]), "-o", str(program(folder, name))]
        run = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError("compilation failed: "+" ".join(cmd)+"\n"+run.stdout.decode(errors="replace")[-2000:])
    with ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
        list(pool.map(one, names))


def pack(files, archive):
    """Write {name: bytes} as a reproducible tar.xz file."""
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for name in sorted(files):
            info = tarfile.TarInfo(name)
            info.size = len(files[name])
            tar.addfile(info, io.BytesIO(files[name]))
    Path(archive).write_bytes(lzma.compress(raw.getvalue(), preset=9 | lzma.PRESET_EXTREME))


def unpack(archive):
    """Read a tar.xz file as {name: bytes}."""
    out = {}
    with tarfile.open(archive, mode="r:xz") as tar:
        for item in tar:
            if item.isfile():
                out[item.name] = tar.extractfile(item).read()
    return out


def fingerprint():
    h = hashlib.sha256(f"{sys.platform} {os.uname().machine if hasattr(os, 'uname') else ''} {CXX}".encode())
    files = [Path(__file__), *TABLES.glob("*.xz"), *(ROOT/"src").rglob("*.?pp")]
    for f in sorted(files, key=lambda f: f.relative_to(ROOT).as_posix()):
        h.update(f.relative_to(ROOT).as_posix().encode()+b"\0"+f.read_bytes())
    return h.hexdigest()


_folder = None


def use_folder(folder):
    """Read programs and tables from this folder. Used by build_tables.py."""
    global _folder
    _folder = Path(folder)


def cache():
    """Folder with the sampling programs in bin/ and the unpacked tables in tables/."""
    return _folder or packaged()


@lru_cache(maxsize=None)
def packaged():
    """Unpack the shipped tables. Everything is built in a new folder, then renamed."""
    if sys.byteorder != "little":
        sys.exit("This program needs a little-endian processor.")
    base = Path(os.environ.get("RANDOM_GROUP_CACHE", str(ROOT/"cache"))).resolve()
    final = base/fingerprint()[:16]
    if final.is_dir():
        return final
    print("First run: compiling and unpacking the tables ...", file=sys.stderr, flush=True)
    temp = base/f"new-{os.getpid()}"
    try:
        temp.mkdir(parents=True)
    except OSError as error:
        sys.exit(f"Cannot write to {base}: {error}. Set RANDOM_GROUP_CACHE to a writable folder.")
    try:
        compile_programs(temp/"bin", ["descendants", "three_line", "three_coupled"])
        for archive in sorted(TABLES.glob("*.tar.xz")):
            for name, data in unpack(archive).items():
                target = temp/"tables"/name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
        try:
            os.replace(temp, final)
        except OSError:          # another process was faster
            if not final.is_dir():
                raise
    finally:
        shutil.rmtree(temp, ignore_errors=True)
    return final


def run(name, *args):
    """Run one of the compiled programs inside the table folder and return its output."""
    here = cache()
    done = subprocess.run([str(program(here/"bin", name)), *map(str, args)], cwd=str(here/"tables"),
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if done.returncode:
        raise RuntimeError(f"{name} failed with code {done.returncode}: "+done.stderr.decode(errors="replace")[-500:])
    return done.stdout.decode("ascii")
