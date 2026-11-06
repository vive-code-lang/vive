#!/usr/bin/env python3
"""Qualify the offline reader with unchanged copies and deliberate corruptions."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
PUBLIC = 'surface/tests/collections/counted/audit.py'


def require(value, message):
    if not value:
        raise ValueError(message)


def document(base, relative, change):
    path = base / relative
    value = json.loads(path.read_bytes())
    change(value)
    path.write_text(json.dumps(value, indent=2) + '\n')


def command_file(base, label, channel):
    report = json.loads((base / 'runtime-normal/report.json').read_bytes())
    index = next(i for i, row in enumerate(report['commands']) if row['label'] == label)
    return base / ('runtime-normal/commands/' + str(index).zfill(4) + '-' + label + '/' + channel + '.txt')


def physical(base, field, value):
    document(base, 'runtime-normal/report.json',
             lambda report: report['jobs'][0]['native']['O0'][0].__setitem__(field, value))
    path = command_file(base, 'while-inline-O0', 'stdout')
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    rows[0][field] = value
    path.write_text(''.join(json.dumps(row) + '\n' for row in rows))


def report_change(relative, change):
    return lambda base: document(base, relative, change)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path, required=True)
    parser.add_argument('--reader-revision', required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    require(not args.out.exists(), 'use a fresh control report')
    raw = subprocess.check_output(['git', 'show', args.reader_revision + ':' + PUBLIC], cwd=ROOT)
    reader = {'__name__': '_frozen_counted_audit'}
    exec(compile(raw, PUBLIC, 'exec', dont_inherit=True, optimize=sys.flags.optimize), reader)
    audit = reader['audit']
    data = dict(status='running', reader_revision=args.reader_revision,
                reader_git_blob=hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
                python_optimize=sys.flags.optimize, controls=[], first_failure=None)

    def save():
        temporary = args.out.with_suffix('.tmp')
        temporary.write_text(json.dumps(data, indent=2) + '\n')
        temporary.replace(args.out)

    mutations = [
        ('native-words-and-stream', lambda base: physical(base, 'words', [1, 0, 0, 0])),
        ('native-bool-is-not-zero', lambda base: physical(base, 'words', [False, 0, 0, 0])),
        ('allocation-count-and-stream', lambda base: physical(base, 'allocation_attempts', 1)),
        ('false-wrong-Core-control', report_change('runtime-normal/report.json',
            lambda value: value['controls'][0].__setitem__('detected', False))),
        ('lost-sanitizer-result', report_change('runtime-normal/report.json',
            lambda value: value['jobs'][0]['native'].pop('sanitized'))),
        ('native-total', report_change('runtime-normal/report.json', lambda value: value.__setitem__('native_count', 427))),
        ('raw-sanitizer-diagnostic', lambda base: command_file(base, 'while-inline-sanitized', 'stderr').write_text('injected sanitizer failure\n')),
        ('frozen-fixture-byte', lambda base: (base / ('fixtures/07353f6a435d7b3b212a5e0edba45b09fb505722/'
            'surface/tests/collections/counted/candidate.vive')).write_bytes(b'changed fixture\n')),
        ('refused-map-publication', lambda base: (base / 'admission-normal/R04-index-assignment/map.json').write_text('new map\n')),
        ('false-first-failure-pass', report_change('failed/edited-normal-01/report.json', lambda value: value.__setitem__('status', 'passed'))),
        ('missing-actor', report_change('runtime-normal/report.json', lambda value: value['commands'].pop(2))),
        ('disabled-observer-assertions', report_change('runtime-normal/report.json', lambda value:
            next(row for row in value['commands'] if row['label'] == 'while-inline-O0-cc')['argv'].append('-DNDEBUG'))),
        ('changed-selected-API', report_change('admission-normal/report.json', lambda value:
            next(row for row in value['commands'] if row['id'].endswith('-count')).__setitem__('stdout', '{}\n'))),
        ('lost-refusal-preservation', report_change('tools-normal/report.json', lambda value:
            next(row for row in value['checks'] if row['label'] == 'compiled-immutable-index')['workspace_after'].__setitem__('injected-product', {}))),
    ]
    save()
    try:
        data['original'] = audit(args.data, args.reader_revision)
        for name, mutate in mutations:
            with tempfile.TemporaryDirectory(prefix='vive-counted-audit-fault-') as temporary:
                copied = Path(temporary) / 'data'
                shutil.copytree(args.data, copied)
                # This positive control prevents a relocation or setup failure
                # from masquerading as successful corruption detection.
                baseline = audit(copied, args.reader_revision)
                require(baseline['status'] == 'passed-offline-downloaded-receipt-audit', 'unchanged copied input failed')
                mutate(copied)
                try:
                    audit(copied, args.reader_revision)
                except (ValueError, KeyError, OSError, TypeError) as error:
                    data['controls'].append(dict(id=name, unchanged_copy_passed=True,
                        corruption_detected=True, error_type=type(error).__name__, message=str(error)))
                else:
                    raise ValueError('reader accepted deliberate corruption: ' + name)
                save()
        require(len(data['controls']) == 14, 'incomplete corruption plan')
        data.update(status='passed-offline-reader-corruption-controls',
                    limits='Copied receipt consistency controls only; no Source/Core/native execution or authenticity proof.')
    except BaseException as error:
        data.update(status='failed', first_failure=dict(type=type(error).__name__, message=str(error)))
        raise
    finally:
        save()


if __name__ == '__main__':
    main()
