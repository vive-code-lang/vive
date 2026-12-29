"""Check a downloaded Vive preview against its Git pin and emit SHA256SUMS."""
import argparse
from base64 import urlsafe_b64encode
import csv
from email.parser import BytesHeaderParser
from hashlib import file_digest
from io import TextIOWrapper
import json
from pathlib import Path
import re
import subprocess
import tomllib
from zipfile import BadZipFile, ZipFile

from scripts.check_cpu_reports import ROOT, TARGETS, require


COMPILER = 'vive/libexec/vive/bin/compiler'
# Linux ARM64 is a wheel-only host. It does not have a CPU report.
WHEEL_TARGETS = sorted((*TARGETS, 'linux_aarch64'))


def check_record(archive, record):
    pending = set(archive.namelist())
    require(len(pending) == len(archive.infolist()), 'duplicate archive member')
    with archive.open(record) as raw, TextIOWrapper(raw, encoding='utf-8', newline='') as stream:
        for name, checksum, size in csv.reader(stream, strict=True):
            require(name in pending, f'unexpected or repeated RECORD entry: {name}')
            pending.remove(name)
            if name == record:
                require(not checksum and not size, 'unexpected RECORD self digest')
                continue
            require(size == str(archive.getinfo(name).file_size), f'wrong size: {name}')
            with archive.open(name) as member:
                digest = file_digest(member, 'sha256').digest()
            expected = urlsafe_b64encode(digest).rstrip(b'=').decode('ascii')
            require(checksum == 'sha256=' + expected, f'wrong digest: {name}')
    if pending:
        raise ValueError(f'missing RECORD entries: {sorted(pending)}')


def review(path, target, version, revision, release, notices):
    tag = 'py3-none-' + target
    distribution = f'vive_compiler-{version}'
    require(path.name == f'{distribution}-{tag}.whl', 'wrong preview filename')
    info = distribution + '.dist-info'
    with path.open('rb') as stream, ZipFile(stream) as archive:
        check_record(archive, info + '/RECORD')
        headers = BytesHeaderParser()
        metadata = headers.parsebytes(archive.read(info + '/METADATA'))
        require(metadata.get_all('Name') == ['vive-compiler'] and metadata.get_all('Version') == [version],
                'wrong Python distribution identity')
        wheel = headers.parsebytes(archive.read(info + '/WHEEL'))
        require(wheel.get_all('Tag') == [tag], 'wrong platform tag')
        for name, value in [('revision', revision), ('version', version), ('compiler-release', release)]:
            require(archive.read('vive/' + name) == (value + '\n').encode(), f'wrong SDK {name}')
        binary = archive.getinfo(COMPILER)
        require(binary.file_size and binary.external_attr >> 16 & 0o111, 'missing executable compiler')
        for name, data in notices.items():
            require(archive.read(f'{info}/licenses/{name}') == data, f'wrong {name}')
        for name in ('LICENSE', 'LICENSES'):
            require(archive.getinfo(f'{info}/licenses/lean/{name}').file_size, f'empty Lean {name}')
        stream.seek(0)
        return file_digest(stream, 'sha256').hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('revision', help='full Git commit of a successful preview wheel run')
    parser.add_argument('directory', type=Path, help='fresh download with one subdirectory per host')
    args = parser.parse_args()
    if not re.fullmatch('[0-9a-f]{40}', args.revision):
        parser.error('expected a full lowercase revision')

    def source(name):
        return subprocess.check_output(['git', 'show', args.revision + ':' + name], cwd=ROOT)

    edition = json.loads(source('docs/spec/compatibility.json'))['edition']
    draft = re.fullmatch(r'[0-9]+\.[0-9]+-draft\.([1-9][0-9]*)', edition)
    if not draft:
        parser.error(f'not a draft edition: {edition}')
    release = tomllib.loads(source('core/lakefile.toml').decode())['version']
    version = f'{release}.dev{draft[1]}+g{args.revision}'
    notices = {name: source(name) for name in ('LICENSE', 'NOTICE')}
    checksums = []
    for target in WHEEL_TARGETS:
        wheels = list((args.directory / target).glob('*.whl'))
        if len(wheels) != 1:
            parser.error(f'{target}: expected one wheel, found {len(wheels)}')
        path = wheels[0]
        try:
            digest = review(path, target, version, args.revision, release, notices)
        except (OSError, ValueError, KeyError, BadZipFile, csv.Error) as error:
            parser.error(f'{target}: {error}')
        checksums.append(f'{digest}  {path.name}')
    # No partial manifest if any other target fails.
    print('\n'.join(checksums))


if __name__ == '__main__':
    main()
