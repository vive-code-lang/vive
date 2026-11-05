#!/usr/bin/env python3
"""Restore a retained Vive evidence group at its original paths."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / 'docs/artifacts/catalog.json'
REPO = 'vive-code-lang/vive'


def members(entry):
    """The exact ignore rules double as the inventory for each immutable asset."""
    start = '# ' + entry['tag'] + '/' + entry['asset']
    lines = (ROOT / entry['directory'] / '.gitignore').read_text().splitlines()
    paths = []
    for line in lines[lines.index(start) + 1:]:
        if line == '# end':
            return paths
        if not line.startswith('/') or '..' in Path(line).parts:
            raise ValueError(f'invalid inventory path: {line}')
        paths.append((Path(entry['directory']) / line[1:]).as_posix())
    raise ValueError(f'unterminated inventory for {start}')


def download(entry, paths, directory, source):
    archive = directory / entry['asset']
    if source != 'git' and shutil.which('gh'):
        result = subprocess.run(['gh', 'release', 'download', entry['tag'], '--repo', REPO,
                                 '--pattern', entry['asset'], '--dir', directory])
        if result.returncode == 0:
            return archive
        if source == 'release':
            raise RuntimeError(f'could not download {entry["asset"]}')
    elif source == 'release':
        raise RuntimeError('GitHub CLI is required for --from release')
    # Old qualification environments can reconstruct the same files using
    # their existing Git transport and the original immutable revision.
    revision = entry.get('git_source')
    if not revision:
        raise RuntimeError(f'{entry["asset"]} requires access to the private GitHub release')
    if subprocess.run(['git', 'cat-file', '-e', revision + '^{tree}'], cwd=ROOT,
                      stderr=subprocess.DEVNULL).returncode:
        subprocess.run(['git', 'fetch', '--no-tags', '--no-write-fetch-head', 'origin', revision],
                       cwd=ROOT, check=True)
    subprocess.run(['git', 'archive', '--format=tar.gz', '-o', archive, revision,
                    '--', *paths], cwd=ROOT, check=True)
    return archive


def restore(entry, source):
    paths = members(entry)
    missing = {path for path in paths if not (ROOT / path).is_file()}
    if not missing:
        return 0
    with tempfile.TemporaryDirectory(prefix='vive-evidence-') as temp:
        inventory = paths + entry.get('tracked_members', [])
        archive = download(entry, inventory, Path(temp), source)
        with tarfile.open(archive) as tar:
            files = {member.name: member for member in tar if member.isfile()}
            if set(files) != set(inventory):
                raise ValueError(f'{entry["asset"]} differs from its inventory')
            for path in sorted(missing):
                dest = ROOT / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                with tempfile.NamedTemporaryFile(dir=dest.parent) as staged:
                    with tar.extractfile(files[path]) as data:
                        shutil.copyfileobj(data, staged)
                    staged.flush()
                    os.chmod(staged.name, files[path].mode & 0o755)
                    try:
                        os.link(staged.name, dest)
                    except FileExistsError:
                        if not dest.is_file():
                            raise
    return len(missing)


def ensure(group):
    for entry in json.loads(CATALOG.read_text())[group]:
        restore(entry, 'auto')


def main():
    catalog = json.loads(CATALOG.read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('list', 'restore'))
    parser.add_argument('groups', nargs='*', metavar='GROUP')
    parser.add_argument('--from', dest='source', choices=('auto', 'release', 'git'), default='auto')
    args = parser.parse_args()
    groups = args.groups or list(catalog)
    for group in groups:
        if group not in catalog:
            parser.error(f'unknown group {group!r}. Available: {", ".join(catalog)}')
        for entry in catalog[group]:
            if args.action == 'list':
                print(f'{group}: {entry["asset"]} ({entry["bytes"]:,} bytes) · {entry["tag"]}')
            else:
                count = restore(entry, args.source)
                if count:
                    print(f'Restored {count} {group} files')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
