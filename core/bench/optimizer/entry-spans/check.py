"""Exercise public span guards against short frames, ordered effects and extreme counts."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, default=CORE / '.lake/build/bin/nativeC')
    parser.add_argument('--runtime', type=Path, default=CORE / 'runtime')
    parser.add_argument('--sanitize', action='store_true')
    parser.add_argument('--counts', action='store_true', help='also run the word-count helper oracle')
    args = parser.parse_args()
    cc = os.environ.get('CC', 'cc')
    flags = ['-O3']
    if args.sanitize:
        flags = ['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-pie', '-no-pie']

    with TemporaryDirectory() as scratch:
        out = Path(scratch)
        units = []
        for entry in ('frame', 'written_first', 'huge', 'recover'):
            unit = out / (entry + '.c')
            with unit.open('w') as output:
                subprocess.run([args.compiler.resolve(), 'export', HERE / 'frames.vive', entry, 'vive_' + entry],
                               stdout=output, check=True)
            units.append(unit)

        def run(name, sources):
            exe = out / name
            subprocess.run([cc, '-std=c11', *flags, '-I', args.runtime, *sources, '-o', exe], check=True)
            subprocess.run([exe], check=True)

        run('frame-host', [*units, HERE / 'host.c'])
        if args.counts:
            run('word-counts', [HERE / 'counts.c'])


if __name__ == '__main__':
    main()
