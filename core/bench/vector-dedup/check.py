"""Compare adjacent-run compaction with groupby and the original heap identities."""
import argparse
from itertools import groupby, product
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
SOURCE = HERE / 'trace.vive'
MASK = 2**64 - 1


def inputs():
    for n in range(8):
        for ranks in product(range(3), repeat=n):
            yield bytes(ranks), -1
    rng = random.Random(17)
    for n in (8, 9, 16, 23, 24):
        for ranks in ([17]*n, range(n), [i%2 for i in range(n)],
                      [i//3 for i in range(n)], [rng.randrange(4) for _ in range(n)]):
            yield bytes(ranks), -1
    ranks = bytes([4, 4, 5, 4, 4, 7, 7, 2, 2])
    for denied in range(len(ranks) + 2):
        yield ranks, denied


def main(sanitize):
    histories = list(inputs())
    flags = ['-fsanitize=address,undefined', '-fno-omit-frame-pointer'] if sanitize else []
    reference = []
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for owners in (False, True):
            name = 'dedup_owners' if owners else 'dedup_words'
            unit = subprocess.check_output([CORE/'.lake/build/bin/nativeC', 'export', SOURCE, name, 'vive_dedup'])
            (tmp/'unit.c').write_bytes(unit)
            exe = tmp/name
            subprocess.run([os.getenv('CC', 'cc'), '-O2', *flags, '-I', CORE/'runtime', '-I', tmp,
                            HERE/'audit.c', '-o', exe], check=True)
            src = ''.join(f'{ranks.hex() or "-"} {denied}\n' for ranks, denied in histories)
            rows = subprocess.check_output([exe], input=src, text=True).splitlines()
            for i, ((ranks, denied), row) in enumerate(zip(histories, rows, strict=True)):
                ok, result, attempts, *events = row.split()
                releases = [tuple(map(int, item.split(','))) for item in events]
                n = len(ranks)
                allocated = int(n > 0) + (n if owners else 0)
                refused = 0 <= denied < allocated
                assert int(ok) == int(not refused) and int(attempts) == (denied + 1 if refused else allocated)
                if refused:
                    assert int(result) == 0
                    ids = list(reversed(range(max(0, denied - 1)))) if owners else []
                    assert releases == [(j + 1, 16, ranks[j]) for j in ids]
                    continue
                runs = [(k, list(g)[0][0]) for k, g in groupby(enumerate(ranks), key=lambda p: p[1])]
                keep = len(runs)
                h = keep
                for rank, _ in reversed(runs):
                    h = (h * 33 + rank) & MASK
                assert int(result) == h
                if owners:
                    identities = [attempt - 1 for attempt, _, _ in releases]
                    assert identities[:n-keep] == [j for j in range(1, n) if ranks[j-1] == ranks[j]]
                    assert all(b == 16 and rank == ranks[attempt-1] for attempt, b, rank in releases)
                    assert identities[n-keep:] == [j for _, j in reversed(runs)]
                else:
                    assert not releases
                    if i % 137 == 0 or 8 <= n <= 24:
                        reference.append(f'{",".join(map(str, ranks)) or "-"} {h}')
        examples = tmp/'examples'
        examples.write_text('\n'.join(reference) + '\n')
        subprocess.run(['lake', 'env', 'lean', '--run', HERE/'Reference.lean', SOURCE, examples], cwd=CORE, check=True)
    print(f'{2*len(histories)} word/owning run traces and {2*len(reference) + 1} reference cases passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize', action='store_true')
    main(parser.parse_args().sanitize)
