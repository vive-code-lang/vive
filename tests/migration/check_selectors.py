"""Check nested selector binding on original and migrated copies without rewriting either."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess


# The original selectors pick the caller, the enclosing loop, and then
# the innermost generated and literal loops respectively. Neither compiler
# is the oracle: both could select the same wrong type.
EXPECTED = {'col748': 0xffff, 'link748': 0xffffffff, 'arg748': 0xff, 'low748': 0xff}


ORIGINALS = Path(__file__).resolve().parent / 'selectors'


def write_controls(directory):
    """Copy the shared draft cases under the compiler's source extension."""
    directory.mkdir()
    for name in EXPECTED:
        (directory / (name + '.vive')).write_bytes((ORIGINALS / (name + '.vive491')).read_bytes())


def check(compiler, directory):
    observations = {}
    for name, maximum in EXPECTED.items():
        source = directory / (name + '.vive')
        digest = sha256(source.read_bytes()).hexdigest()
        result = json.loads(subprocess.check_output(
            [compiler, 'opt', 'probe', source, 'run', '--', '0'], text=True))
        if sha256(source.read_bytes()).hexdigest() != digest:
            raise ValueError(f'{name}: source changed during probe')
        expected = {'status': 'ok', 'result': maximum}
        observations[name] = dict(source_sha256=digest, expected=maximum,
                                  reference=result['reference'], native=result['native'],
                                  passed=result['match'] is True and result['reference'] == expected
                                  and result['native'] == expected)
    return dict(version=subprocess.check_output([compiler, '--version'], text=True).strip(),
                observations=observations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    prepare = modes.add_parser('prepare', help='write draft controls to a new directory')
    prepare.add_argument('original', type=Path)
    compare = modes.add_parser('compare', help='run both sets of copies against independent maxima')
    compare.add_argument('original', type=Path)
    compare.add_argument('migrated', type=Path)
    compare.add_argument('--baseline', required=True, help='draft compiler launcher')
    compare.add_argument('--candidate', required=True, help='candidate compiler launcher')
    args = parser.parse_args()
    if args.mode == 'prepare':
        write_controls(args.original)
        return 0
    if args.original.samefile(args.migrated):
        parser.error('keep the original and rewritten inputs separate')
    for name in EXPECTED:
        original = args.original / (name + '.vive')
        if original.samefile(args.migrated / original.name):
            parser.error(f'{name}: migrated file aliases the original')
        if original.read_bytes() != (ORIGINALS / (name + '.vive491')).read_bytes():
            parser.error(f'{name}: original differs from retained draft source')
    report = dict(original=check(args.baseline, args.original), migrated=check(args.candidate, args.migrated))
    print(json.dumps(report, indent=2))
    return int(not all(row['passed'] for side in report.values() for row in side['observations'].values()))


if __name__ == '__main__':
    raise SystemExit(main())
