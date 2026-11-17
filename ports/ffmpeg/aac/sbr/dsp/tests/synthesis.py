"""Compare QMF permutations, filter output and prediction samples through each registered table."""
import argparse
from io import BytesIO
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from upstream.avclient import client_link


def client(product, fixed, out):
    cmd = client_link(product)
    exe = out / (product.name + str(fixed))
    cmd[1:1] = ["-I", product, "-I", product / "src", f"-DUSE_FIXED={fixed}", HERE / "synthesis.c"]
    cmd[cmd.index("-o") + 1] = exe
    subprocess.run(cmd, cwd=product, check=True)
    return exe


def observe(exe, flags):
    pipe = BytesIO(subprocess.check_output([exe, str(flags)]))
    result = {}
    while line := pipe.readline():
        key, case, size = line.split()
        result[key.decode(), int(case)] = pipe.read(int(size))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    bad = False
    for fixed in (1, 0):
        with TemporaryDirectory() as temp:
            exes = [client(p.resolve(), fixed, Path(temp)) for p in (args.stock, args.candidate)]
            for flags in ([0] if fixed else [0, -1]):
                a, b = [observe(exe, flags) for exe in exes]
                diffs = {}
                for key in sorted(a.keys() | b.keys()):
                    if a[key] != b[key]:
                        at = next(i for i, (u, v) in enumerate(zip(a[key], b[key])) if u != v)
                        at &= ~3
                        diffs.setdefault(key[0], []).append((key[1], at, a[key][at:at+4].hex(), b[key][at:at+4].hex()))
                if diffs:
                    for name, cases in diffs.items():
                        print(f"fixed={fixed} cpu={flags} {name}: {len(cases)} mismatches; "
                              f"first two (case, offset, stock, checked) = {cases[:2]}")
                    bad = True
                else:
                    print(f"{platform.machine()} fixed={fixed} cpu={flags}: {len(a)} exact registered results")

    if bad:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
