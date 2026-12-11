"""Exercise repeated, projected and recursively returned byte views through native C."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]


def check(binary, cc, sanitize):
    flags = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'] if sanitize else []
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        generated = []
        for name in ('aliases', 'lifetime', 'walk', 'window_at', 'literal_at', 'literal_window'):
            source = work / (name + '.c')
            with source.open('w') as output:
                subprocess.run([binary, 'export', HERE / 'aliases.vive', name, 'vive_' + name], stdout=output, check=True)
            generated.append(source)
        exe = work / 'host'
        subprocess.run([cc, '-std=c11', '-O3', *flags, '-I', CORE / 'runtime', *generated, HERE / 'host.c', '-o', exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native-c', type=Path, default=CORE / '.lake/build/bin/nativeC')
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    parser.add_argument('--sanitize', action='store_true')
    args = parser.parse_args()
    check(args.native_c, args.cc, args.sanitize)
