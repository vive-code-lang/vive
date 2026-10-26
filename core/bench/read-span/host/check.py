"""Exercise public borrowed word spans across the generated C boundary."""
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
    parser.add_argument('--sanitize', action='store_true')
    args = parser.parse_args()
    compiler = args.compiler.resolve()
    with TemporaryDirectory() as directory:
        temp = Path(directory)
        units = []
        sources = [(HERE / 'entries.vive', ('read_at', 'count_words', 'mixed', 'retry_cap')),
                   (CORE / 'std/search.vive', ('lower_bound', 'upper_bound', 'binary_search'))]
        for source, entries in sources:
            for entry in entries:
                unit = temp / (entry + '.c')
                with unit.open('w') as out:
                    subprocess.run([compiler, 'export', source, entry, 'vive_' + entry], stdout=out, check=True)
                units.append(unit)
        for signature, body, error in [
            ('a:span out?:word ok = out err =', 'owner.store a 0 1 ?', 'expected owner, found span'),
            ('a:span b?:span out?:word ok a b out err a', 'span.open b a 0 0 ?', 'must remain live on both exits'),
            ('a:ref<word> out?:word ok = out err =', '', 'borrowed word/byte views'),
        ]:
            source = temp / 'invalid.vive'
            source.write_text(f'import storage\nproc bad in {signature}\n  {body}\n  set out 0\n  return ok\nend\n')
            failure = subprocess.run([compiler, 'export', source, 'bad', 'vive_bad'], capture_output=True, text=True)
            assert failure.returncode and error in failure.stderr, failure.stderr
        cc = os.environ.get('CC', 'cc')
        flags = ['-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all',
                 '-fno-pie', '-no-pie'] if args.sanitize else ['-O3']
        wraps = ['-Wl,--wrap=' + symbol for symbol in ('malloc', 'calloc', 'realloc', 'free')]
        executable = temp / 'check'
        subprocess.run([cc, '-std=c11', *flags, '-I', CORE / 'runtime', *units, HERE / 'check.c',
                        *wraps, '-o', executable], check=True)
        subprocess.run([executable], check=True)


if __name__ == '__main__':
    main()
