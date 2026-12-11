#!/usr/bin/env python3
"""Restore retained Vive evidence from a Git-maintained inventory."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile

# A port can link this script from its pinned compiler and keep its own catalog.
ROOT = Path(__file__).parents[1].resolve()
CATALOG = ROOT / 'docs/artifacts/catalog.json'
REPO = 'vive-code-lang/vive'
CACHE_FORMAT = 'evidence-cache-v1'
CACHE_PREFIX = ('.research-cache', 'evidence', 'pattern-in-scope')


def _relative(value, neutral=True):
    if (type(value) is not str or not value or '\\' in value or any(ord(c) < 32 or ord(c) == 127 for c in value) or
            value.startswith('/') or PurePosixPath(value).as_posix() != value or
            any(part in ('.', '..') for part in value.split('/')) or
            (neutral and any(part in ('.local', '.git', '.research-cache') for part in value.split('/')))):
        raise ValueError('unsafe evidence inventory path')
    value.encode('utf-8')
    return value


def _strict_json(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            if key in result:
                raise ValueError('duplicate inventory JSON key')
            result[key] = value
        return result
    def bad(value):
        raise ValueError('noninteger inventory number: ' + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_float=bad, parse_constant=bad)


def cache_inventory(entry):
    required = {'restore_format', 'tag', 'asset', 'directory', 'inventory', 'bytes'}
    if not required <= set(entry) <= required | {'source_revision'}:
        raise ValueError('unknown/missing cache catalog fields; release-only format')
    if (entry['restore_format'] != CACHE_FORMAT or type(entry['bytes']) is not int or entry['bytes'] < 0 or
            not isinstance(entry['tag'], str) or not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]*', entry['tag']) or
            not isinstance(entry['asset'], str) or not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]*\.tar\.gz', entry['asset'])):
        raise ValueError('invalid cache catalog entry')
    if 'source_revision' in entry and (type(entry['source_revision']) is not str or
            not re.fullmatch('[0-9a-f]{40}', entry['source_revision'])):
        raise ValueError('full producing source revision required')
    parts = PurePosixPath(_relative(entry['directory'], neutral=False)).parts
    if len(parts) != 4 or parts[:3] != CACHE_PREFIX or not re.fullmatch('[a-z0-9][a-z0-9-]*', parts[3]):
        raise ValueError('unknown evidence cache target root')
    inventory = _relative(entry['inventory'])
    if (PurePosixPath(inventory).parts[:3] != ('docs', 'artifacts', 'inventories') or
            len(PurePosixPath(inventory).parts) != 4 or not inventory.endswith('.json')):
        raise ValueError('inventory must be a direct maintained inventory JSON file')
    path = ROOT / inventory
    if path.resolve() != path or not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError('nonregular/redirected maintained inventory')
    value = _strict_json(path.read_bytes())
    if (type(value) is not dict or set(value) != {'format', 'files'} or
            value['format'] != 'vive-evidence-cache-inventory/1' or type(value['files']) is not list or
            not 0 < len(value['files']) <= 20000):
        raise ValueError('invalid evidence cache inventory')
    files = {}
    for row in value['files']:
        if type(row) is not dict or set(row) != {'path', 'bytes', 'mode', 'sha256'}:
            raise ValueError('invalid evidence member record')
        member = _relative(row['path'])
        if (member in files or type(row['bytes']) is not int or row['bytes'] < 0 or
                type(row['mode']) is not str or not re.fullmatch('0[0-7]{3}', row['mode']) or
                type(row['sha256']) is not str or not re.fullmatch('[0-9a-f]{64}', row['sha256'])):
            raise ValueError('duplicate/invalid evidence member record')
        files[member] = row
    if any(str(parent) in files for member in files for parent in PurePosixPath(member).parents if str(parent) != '.'):
        raise ValueError('overlapping evidence file members')
    total = sum(row['bytes'] for row in files.values())
    if total != entry['bytes'] or total > 256 * 1024 * 1024:
        raise ValueError('evidence inventory byte total/bound differs')
    return files


def _cache_dirs(path, create=False):
    """Walk only the selected canonical cache hierarchy; never follow a link."""
    current = ROOT
    for part in path.relative_to(ROOT).parts:
        current /= part
        if not os.path.lexists(current):
            if not create:
                return False
            current.mkdir()
        if current.resolve() != current or not stat.S_ISDIR(current.lstat().st_mode):
            raise ValueError('nonregular/redirected cache directory')
    return True


def _cache_match(path, row):
    if path.resolve() != path or not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError('nonregular/redirected cache member')
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW), 'rb') as data:
        before = os.fstat(data.fileno())
        if not stat.S_ISREG(before.st_mode):
            raise ValueError('nonregular opened cache member')
        digest = hashlib.sha256()
        while chunk := data.read(1024 * 1024):
            digest.update(chunk)
        after = os.fstat(data.fileno())
    stable = lambda info: (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns,
                           info.st_ctime_ns, info.st_mode, info.st_uid, info.st_gid, info.st_nlink)
    if (before.st_size != row['bytes'] or stat.S_IMODE(before.st_mode) != int(row['mode'], 8) or
            digest.hexdigest() != row['sha256'] or stable(before) != stable(after)):
        raise ValueError('existing cache member differs; never overwrite')


def _cache_existing(dest, files):
    if not _cache_dirs(dest):
        return set()
    directories = {str(parent) for name in files for parent in PurePosixPath(name).parents if str(parent) != '.'}
    present = set()
    for path in dest.rglob('*'):
        relative = path.relative_to(dest).as_posix()
        if path.resolve() != path or path.is_symlink():
            raise ValueError('redirected cache node')
        if stat.S_ISDIR(path.lstat().st_mode) and relative in directories:
            continue
        if relative not in files:
            raise ValueError('unknown node in evidence cache target')
        _cache_match(path, files[relative]); present.add(relative)
    return present


def restore_cache(entry, source):
    """Release-only new assets; verified resumable per-file publication."""
    files = cache_inventory(entry)
    if source not in ('auto', 'release'):
        raise ValueError('cache evidence is release-only; no Git fallback')
    dest = ROOT / entry['directory']
    present = _cache_existing(dest, files)
    missing = set(files) - present
    if not missing:
        return 0
    temp_parent = Path(tempfile.gettempdir()).resolve(strict=True)
    with tempfile.TemporaryDirectory(dir=temp_parent, prefix='vive-evidence-cache-') as temp:
        work = Path(temp)
        archive = download(entry, list(files), work, 'release')
        staged = work / 'verified'; staged.mkdir()
        with tarfile.open(archive) as tar:
            unseen = set(files)
            for member in tar:
                name = _relative(member.name)
                if name not in files:
                    raise ValueError('cache archive differs from exact inventory')
                if not member.isfile() or name not in unseen:
                    raise ValueError('duplicate/nonregular evidence archive member')
                unseen.remove(name)
                row = files[name]
                if member.size != row['bytes'] or member.mode != int(row['mode'], 8):
                    raise ValueError('archive member size/mode differs')
                target = staged / name; target.parent.mkdir(parents=True, exist_ok=True)
                with tar.extractfile(member) as data, target.open('xb') as output:
                    shutil.copyfileobj(data, output)
                target.chmod(int(row['mode'], 8)); _cache_match(target, row)
            if unseen:
                raise ValueError('cache archive differs from exact inventory')
        # No destination writes occur until the entire archive has validated.
        _cache_dirs(dest, create=True)
        count = 0
        for name in sorted(missing):
            target = dest / name; _cache_dirs(target.parent, create=True)
            # /tmp and the checkout may be different filesystems. The final
            # no-overwrite link must use a verified same-directory temporary.
            with tempfile.NamedTemporaryFile(dir=target.parent) as local:
                with (staged / name).open('rb') as data:
                    shutil.copyfileobj(data, local)
                local.flush(); os.chmod(local.name, int(files[name]['mode'], 8))
                _cache_match(Path(local.name), files[name])
                try:
                    os.link(local.name, target)
                    count += 1
                except FileExistsError:
                    _cache_match(target, files[name])
        if _cache_existing(dest, files) != set(files):
            raise ValueError('incomplete cache publication')
        return count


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
    revision = entry.get('git_source')
    if not revision:
        raise RuntimeError(f'{entry["asset"]} requires access to the GitHub release')
    if subprocess.run(['git', 'cat-file', '-e', revision + '^{tree}'], cwd=ROOT,
                      stderr=subprocess.DEVNULL).returncode:
        subprocess.run(['git', 'fetch', '--no-tags', '--no-write-fetch-head', 'origin', revision],
                       cwd=ROOT, check=True)
    archive = directory / 'restore.tar'
    subprocess.run(['git', 'archive', '--format=tar', '-o', archive, revision,
                    '--', *paths], cwd=ROOT, check=True)
    return archive


def restore(entry, source):
    if 'restore_format' in entry:
        if entry['restore_format'] != CACHE_FORMAT:
            raise ValueError('unknown artifact restore format')
        return restore_cache(entry, source)
    paths = members(entry)
    missing = {path for path in paths if not (ROOT / path).is_file()}
    if not missing:
        return 0
    with tempfile.TemporaryDirectory(prefix='vive-evidence-') as temp:
        inventory = paths + entry.get('tracked_members', [])
        archive = download(entry, inventory, Path(temp), source)
        with tarfile.open(archive) as tar:
            prefix = entry['directory'] + '/' if entry.get('relative_members') else ''
            files = {prefix + member.name: member for member in tar if member.isfile()}
            if set(files) != set(inventory):
                raise ValueError(f'{entry["asset"]} differs from its inventory')
            # After checking the full inventory, decompress in archive order.
            for path in sorted(missing, key=lambda path: files[path].offset):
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
