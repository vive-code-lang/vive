"""Generated export publication preserves existing files and dangling links.

Use an already built nativeC. This checks file behavior, not C execution or
whole-directory atomicity. All outputs belong to one temporary directory.
"""
from pathlib import Path
import argparse
import stat
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
SOURCE = CORE / 'bench/host-results/results.vive'


def require(value, message):
    if not value:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native', type=Path, default=CORE / '.lake/build/bin/nativeC')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-publication-') as temporary:
        root = Path(temporary)

        def export(destination):
            subprocess.run([args.native.resolve(), 'export-many', SOURCE,
                            destination, 'one', 'vive_publication',
                            '--value-root', 'vive_publication'], check=True)

        baseline = root / 'baseline'
        export(baseline)
        names = ['vive_publication.c', 'vive_publication.h']
        expected = {name: (baseline / name).read_bytes() for name in names}
        require(all(expected.values()), 'incomplete generated products')

        regular = root / 'regular'
        regular.mkdir()
        before = {}
        for name in names:
            path = regular / name
            path.write_text('old product')
            path.chmod(0o640)
            before[name] = path.stat().st_ino
        export(regular)
        for name in names:
            path = regular / name
            require(path.read_bytes() == expected[name], 'regular content differs')
            require(path.stat().st_ino == before[name], 'regular inode replaced')
            require(stat.S_IMODE(path.stat().st_mode) == 0o640, 'regular mode changed')

        for dangling in (False, True):
            destination = root / ('dangling' if dangling else 'links')
            destination.mkdir()
            links = {}
            for name in names:
                target = destination / ('target-' + name)
                if not dangling:
                    target.write_text('old referent')
                    target.chmod(0o600)
                link = destination / name
                link.symlink_to(target.name)
                links[name] = link.lstat().st_ino
            export(destination)
            for name in names:
                link = destination / name
                target = destination / ('target-' + name)
                require(link.is_symlink(), 'generated output replaced a symlink')
                require(link.lstat().st_ino == links[name], 'symlink inode changed')
                require(target.read_bytes() == expected[name], 'referent content differs')
                if not dangling:
                    require(stat.S_IMODE(target.stat().st_mode) == 0o600,
                            'existing referent mode changed')
    print('PASS: fresh, existing-file and existing/dangling-link C/header publication')


if __name__ == '__main__':
    main()
