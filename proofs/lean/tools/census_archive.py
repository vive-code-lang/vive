# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Read the small inputs before the per-entry observations in a census archive."""
from contextlib import contextmanager
import json
from pathlib import Path
import tarfile
from tempfile import TemporaryDirectory


def save(work, path):
    with TemporaryDirectory(dir=path.parent) as d:
        result = Path(d) / 'census.tar.xz'
        with tarfile.open(result, 'w:xz', preset=1) as archive:
            for name in ('meta.json', 'cohort.json', 'summary.json', 'fixture', 'results.jsonl'):
                archive.add(work / name, arcname=name)
        result.replace(path)


def _member(archive, name):
    # A lookup by name scans to EOF, then rewinds and decompresses the report again.
    for member in archive:
        if member.name == name:
            return archive.extractfile(member)
    raise KeyError(name)


def repeat(path, prepared):
    with tarfile.open(path) as archive:
        meta = json.load(_member(archive, 'meta.json'))
        cohort = json.load(_member(archive, 'cohort.json'))
        if prepared is not None:
            for member in archive:
                if member.name == 'results.jsonl':
                    break
                if member.name.startswith('fixture/'):
                    archive.extract(member, prepared.parent, filter='data')
        return meta, cohort


@contextmanager
def observations(path, header=None):
    with tarfile.open(path) as archive:
        info = json.load(_member(archive, header)) if header else None
        yield info, map(json.loads, _member(archive, 'results.jsonl'))
