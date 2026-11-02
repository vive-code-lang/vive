"""Prepare the source-pinned compilers used by the checked lane studies."""
import gzip
import json
from pathlib import Path

from benchmarks.toolchain_sources import build_issuer, issuer_lock, prepare_core

HERE = Path(__file__).resolve().parent
BEFORE = 'b5df8260c36f9208b1617c1a51c9fc84aace0bed'
AFTER = 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'
ORIGINAL = 'f1fc28fed5e1450c1caa1d04ff08f7180c7ec3dc'


def prepare(repo, cache, role, *, lake='lake', source_only=False, recipes=None):
    with gzip.open(HERE / 'issuer-sources.json.gz', 'rt') as source:
        record = json.load(source).get(role)
    if record is None and recipes is not None:
        record = recipes.get(role)
    pin = record['revision'] if record else {'before': BEFORE, 'after': AFTER, 'f1fc28fe': ORIGINAL}.get(role, role)
    arguments = {}
    if record:
        patch = cache / 'patches' / (role + '.patch')
        with issuer_lock(patch):
            if not patch.exists():
                patch.write_text(record['patch'])
        arguments = {'base': record['base'], 'patch': patch}
    if source_only:
        return prepare_core(repo, cache, pin, **arguments)
    return build_issuer(repo, cache, pin, lake, **arguments)
