"""Compare cached and composed HashMap entry lifecycles against Rust and C++."""
import argparse
from importlib import import_module
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
from bench.lifecycles import compare_lifecycles

ordered = import_module('bench.ordered-entry.measure')


def digest(kind, n, mode):
    # Both clients observe entries in the same known key order during removal.
    return ordered.digest(kind, n, mode & 1)


def payloads(kind, n):
    return 4 * n + ordered.hit_count(kind, n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--cpu', type=int)
    args = parser.parse_args()
    args.previous_core = CORE
    args.previous_revision = args.source_revision
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / 'std').symlink_to(CORE / 'std', target_is_directory=True)
        client = root / 'bench/map-entry'
        client.mkdir(parents=True)
        (client.parent / 'ordered').symlink_to(HERE.parent / 'ordered', target_is_directory=True)
        shutil.copy2(HERE / 'composed.vive', client / 'composed.vive')
        (client / 'entry.vive').write_text((HERE / 'entry.vive').read_text().replace('import cached.vive', 'import composed.vive'))
        workloads = []
        for kind in ('entry_hits','entry_misses'):
            source = client / (kind + '.vive')
            shutil.copy2(HERE / source.name, source)
            workloads.append((kind, HERE, 'controls', range(4), source))
        compare_lifecycles(args, CORE, workloads, digest, payloads, comparison='composed')


if __name__ == '__main__':
    main()
