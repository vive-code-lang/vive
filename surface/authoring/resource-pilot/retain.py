#!/usr/bin/env python3
"""Retain qualification observations without generated C or local path prefixes."""
import argparse
import json
from pathlib import Path

from grader import ROOT, load_cases


def validate(record):
    assert record['status'] == 'passed'
    assert record['source_start'] == record['source_end']
    cases = load_cases()
    assert {c['label'] for c in record['accepted']} == {
        task+'-'+language for task in cases for language in ('surface', 'core')}
    assert len(record['accepted']) == 6 and len(record['mutants']) == 8
    release = record.get('release_controls', [])
    if release:
        assert len(release) == 1 and release[0]['label'] == 'release-wrapper'
        assert release[0]['task'] == 'larger_roundtrip' and release[0]['language'] == 'core'
    for control in record['accepted'] + release:
        task, language = ((control['task'], control['language']) if 'task' in control else
                          control['label'].rsplit('-', 1))
        grade = control['grade']
        assert grade['accepted'] and grade['stage'] == 'accepted'
        expected = [case['expected'] for case in cases[task]]
        reference = [{k: row[k] for k in ('status', 'words', 'allocation_attempts')}
                     | dict(elements_held=0, fault=None) for row in expected]
        modes = ('inline', 'shared') if language == 'surface' else ('direct',)
        assert set(grade['observations']) == {mode+'-'+profile for mode in modes
            for profile in ('reference', 'clang_O0', 'clang_O2', 'gcc_O2', 'sanitized')}
        commands = {c['label']: c for c in grade['commands']}
        assert len(commands) == len(grade['commands'])
        assert all(c['exit_code'] == 0 and not c['timed_out'] for c in commands.values())
        for mode in modes:
            for profile in ('reference', 'clang_O0', 'clang_O2', 'gcc_O2', 'sanitized'):
                key = mode+'-'+profile
                wanted = reference if profile == 'reference' else expected
                assert grade['observations'][key] == wanted
                assert [json.loads(line) for line in commands[key]['stdout'].splitlines()] == wanted
                if profile == 'sanitized': assert not commands[key]['stderr']
            assert mode+'-export' in commands
    for mutant in record['mutants']:
        grade = mutant['grade']
        assert not grade['accepted'] and grade['stage'] == 'reference'
        assert 'expected' in grade['feedback'] and 'observed' in grade['feedback']
        assert all(c['exit_code'] == 0 and not c['timed_out'] for c in grade['commands'])


def expand(document):
    def visit(value):
        if isinstance(value, dict):
            if set(value) == {'$ref'}: return visit(document['pool'][value['$ref']])
            return {k: visit(v) for k, v in value.items()}
        if isinstance(value, list): return list(map(visit, value))
        return value
    return visit(document['record'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--raw', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', type=Path)
    args = parser.parse_args()
    if args.check:
        validate(expand(json.loads(args.check.read_text())))
        print('PASS: actual client/release controls and eight admitted policy mutants')
        return
    assert args.raw and args.output
    raw = json.loads(args.raw.read_text())
    validate(raw)
    for control in raw['accepted']+raw['mutants']+raw.get('release_controls', []):
        for command in control['grade']['commands']:
            command['stdout_bytes'] = len(command['stdout'].encode())
            if command['label'].endswith('-export'):
                command['stdout'] = 'Generated C remains outside Git.'
    normalized = json.loads(json.dumps(raw).replace(str(args.raw.resolve().parent), '$RUNS').replace(str(ROOT), '$VIVE_ROOT'))
    pool, seen = {}, {}
    def compact(value):
        if isinstance(value, dict): value = {k: compact(v) for k, v in value.items()}
        elif isinstance(value, list): value = list(map(compact, value))
        key = json.dumps(value, sort_keys=True, separators=(',', ':'))
        if isinstance(value, (dict, list, str)) and len(key) > 500:
            if key not in seen:
                name = 'value-'+str(len(pool))
                seen[key] = name
                pool[name] = value
            return {'$ref': seen[key]}
        return value
    result = dict(schema_version=1, record=compact(normalized), pool=pool,
        provenance='Qualification source/tool pins, authored control source, actual command receipts and observations. Generated C omitted, local prefixes normalized, repeated data reversibly pooled. No model request, new execution or correctness proof is implied.')
    assert expand(result) == normalized
    validate(expand(result))
    args.output.write_text(json.dumps(result, indent=2)+'\n')


if __name__ == '__main__':
    main()
