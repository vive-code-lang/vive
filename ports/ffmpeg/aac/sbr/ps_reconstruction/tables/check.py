"""Compare every PS coefficient built by the upstream and checked table initializers."""
import argparse
import io
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from upstream.avcodec_client import compile_client


def coefficients(build, include, directory, fixed, checked, cc, archive):
    driver = directory / f'tables-{fixed}-{checked}'
    flags = ['-O3', '-fno-math-errno', '-fno-signed-zeros', '-I' + str(include),
             '-DUSE_FIXED=' + str(fixed), '-DPS_CHECKED=' + str(checked)]
    compile_client(build, HERE / 'client.c', driver, flags=flags, cc=cc,
                   archive=archive if checked else None)
    data = io.BytesIO(subprocess.check_output([driver]))
    fields = {}
    while line := data.readline():
        name, n = line.split()
        fields[name.decode()] = data.read(int(n))
    return fields


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('stock', type=Path)
    ap.add_argument('checked', type=Path)
    ap.add_argument('include', type=Path)
    ap.add_argument('--kind', choices=['float', 'fixed', 'both'], default='both')
    ap.add_argument('--cc')
    ap.add_argument('--archive', type=Path)
    a = ap.parse_args()
    with tempfile.TemporaryDirectory() as d:
        for kind in ['float', 'fixed'] if a.kind == 'both' else [a.kind]:
            values = [coefficients(b.resolve(), a.include.resolve(), Path(d), int(kind == 'fixed'), n, a.cc, a.archive)
                      for n, b in enumerate([a.stock, a.checked])]
            before, after = values
            assert before.keys() == after.keys()
            failed = []
            for name, expected in before.items():
                observed = after[name]
                assert len(expected) == len(observed)
                mismatches = [(i // 4, expected[i:i+4].hex(), observed[i:i+4].hex())
                              for i in range(0, len(expected), 4) if expected[i:i+4] != observed[i:i+4]]
                if mismatches:
                    failed.append((name, len(mismatches), mismatches[:4]))
            print(kind, len(before), 'tables,', sum(map(len, before.values())) // 4, 'coefficients;', failed or 'all exact', flush=True)
            if failed:
                raise SystemExit(1)
