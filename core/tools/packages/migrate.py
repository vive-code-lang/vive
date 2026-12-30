# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Preview a draft-522 source package on the draft-523 reader before replacing files."""
from pathlib import Path
import json
import re
import sqlite3
import sys
from tempfile import TemporaryDirectory
import time

from .. import input_parser
from .build import compiler_binary
from .cache import files_current, file_stamps, metadata_key
from .comparison import compare, snapshot
from .compiler import package_compiler
from .manifest import encode
from .replacements import candidates, digest, edit, open_regular, plan, position, unique_fields
from .staging import stage


BASELINE = '578b8cbd47a40c5ce46f0ed8293ec93e4bf4254b'
STALE = 'migration inputs changed; generate and review a fresh preview'
MODE = re.compile(r"^(.+\.vive):(\d+):(\d+): S_SYNTAX: ambiguous '(view|edit|take|val)' in input group", re.M)


def read_document(path):
    with open_regular(path) as (stream, _):
        return json.loads(stream.read().decode('utf-8'), object_pairs_hook=unique_fields)


def checked(root, binary, work, *, reviewer=None):
    work.mkdir()
    with package_compiler(binary) as compiler:
        return snapshot(root, (), binary, compiler, work, explain_calls=True, explain_steps=True, reviewer=reviewer)


def quote_mode(error, tree, root, sources, spans):
    """Only the new reader can identify such a name. Never rewrite by text search."""
    match = MODE.search(str(error))
    if not match:
        raise ValueError(f'{error}\nNo automatic rewrite; supply explicit --edits for review.') from error
    path, line, column, word = match.groups()
    name = (tree / path).relative_to(tree).as_posix()
    source = root / name
    if source not in sources:
        raise ValueError(f'cannot rewrite a dependency: {name}')
    data, _ = edit.read_source(source)
    text = data.decode('utf-8')
    # Coordinates refer to the staged version. Previous insertions on this
    # line add two scalar positions each, but do not change the line count.
    start = 0
    for _ in range(int(line) - 1):
        start = text.index('\n', start) + 1
    offset = start + int(column) - 1
    for span in spans:
        if span['file'] == name and start <= span['start'] < offset:
            offset -= 2
    if not text.startswith(word, offset):
        raise ValueError('ambiguous source mapping; supply explicit --edits')
    return dict(file=name, start=offset, stop=offset + len(word), before=word, text=f'`{word}`')


def migrate(args, binary, work):
    started = time.time_ns()
    root = args.project.resolve(strict=True)
    if not root.is_dir() or args.project.absolute() != root:
        raise ValueError('select a direct package directory')
    sdk = args.previous_sdk.resolve(strict=True)
    previous = compiler_binary(sdk / 'libexec/vive/bin/compiler')
    revision = sdk / 'revision'
    if revision.read_text().strip() != BASELINE:
        raise ValueError(f'expected the draft.522 SDK at {BASELINE}')
    # Admission and public contracts belong to the selected revision.
    # Use the same checked-frame reader on both sides of the migration.
    with package_compiler(binary) as reviewer:
        before = checked(root, previous, work / 'old', reviewer=reviewer)
    sources, inputs = set(), set(map(Path, before.inputs))
    for pkg, row in before.receipts:
        files = set(map(Path, row['files']))
        inputs.update(files)
        if pkg.identity == before.package:
            providers = {pkg.path.parent / path for pair in pkg.providers.items() for path in pair}
            sources.update(files - providers)
    document = args.proposal or args.edits
    watched = [*inputs, previous, binary, revision]
    if document:
        if document.resolve(strict=True) in inputs:
            raise ValueError('keep the migration document separate from package inputs')
        watched.append(document)
    stamps = file_stamps(watched)
    if any(s[-1] > started for s in stamps.values()):
        raise ValueError(STALE)

    def verify():
        before.verify()
        if not files_current(stamps) or args.project.resolve(strict=True) != root:
            raise ValueError(STALE)

    pins = dict(schema=1, source=args.source, target=args.target, package=before.package,
                previous=digest(previous), compiler=digest(binary),
                inputs=metadata_key([(str(p), digest(p)) for p in sorted(inputs)]))
    saved = read_document(document) if document else None
    if args.proposal:
        if not isinstance(saved, dict) or saved.get('status') != 'preview':
            raise ValueError('expected a successful migration preview')
        spans = saved.get('spans')
    else:
        spans = saved if document else []
    if document:
        if not isinstance(spans, list) or not spans:
            raise ValueError('expected a nonempty list of source changes')
        for span in spans:
            if not isinstance(span, dict) or not isinstance(span.get('before'), str):
                raise ValueError('each migration edit needs its exact original text in before')
        candidates([{k: v for k, v in row.items() if k != 'before'} for row in spans], root, sources, False)
        spans.sort(key=position)
        if args.proposal and metadata_key([pins, spans]) != saved.get('revision'):
            raise ValueError(STALE)

    staged = work / 'candidate'
    for attempt in range(65):
        updates = plan(root, spans, True)
        if not attempt:
            stage(before, root, staged, {path: row[1] for path, row in updates.items()})
        else:
            path = root / added['file']
            (staged / added['file']).write_bytes(updates[path][1])
        try:
            after = checked(staged, binary, work / f'new-{attempt}')
        except ValueError as error:
            if document or attempt == 64:
                raise
            added = quote_mode(error, staged, root, sources, spans)
            spans.append(added)
            spans.sort(key=position)
            continue
        break
    delta = compare(before, after)
    after.verify()
    verify()
    changes = any(value for key, value in delta.items() if key.startswith('changed_'))
    report = dict(**pins, status='changed' if changes else 'preview', spans=spans,
                  revision=metadata_key([pins, spans]), comparison=delta)
    if args.apply and not changes:
        if not updates:
            raise ValueError('no source changes to publish')
        with edit.edit_lock():
            publication = edit.publish_many(updates, verify)
        report.update(status='applied', publication='per-file', **publication)
    return report


def main(args=None, *, compiler_path=None):
    parser = input_parser('vive migrate')
    parser.description = __doc__
    parser.add_argument('project', type=Path, nargs='?', default=Path('.'))
    parser.add_argument('--from', dest='source', choices=['draft.522'], required=True)
    parser.add_argument('--to', dest='target', choices=['draft.523'], required=True)
    parser.add_argument('--previous-sdk', type=Path, required=True, help='trusted draft.522 wheel package directory')
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--edits', type=Path, help='explicit file/start/stop/before/text replacement list')
    source.add_argument('--proposal', type=Path, help='previously reviewed preview JSON')
    action = parser.add_mutually_exclusive_group()
    action.add_argument('--preview', action='store_true', help='compare without writing (default)')
    action.add_argument('--apply', action='store_true', help='recheck and apply the unchanged proposal')
    ns = parser.parse_args(args)
    if ns.apply and not ns.proposal:
        parser.error('--apply requires a reviewed --proposal')
    try:
        with TemporaryDirectory(prefix='vive-migrate-') as directory:
            report = migrate(ns, compiler_binary(compiler_path), Path(directory).resolve(strict=True))
    except (ValueError, KeyError, OSError, edit.EditError, sqlite3.Error) as error:
        print(encode(dict(status='rejected', message=str(error))), file=sys.stderr)
        return 2
    print(encode(report))
    return int(report['status'] == 'changed')
