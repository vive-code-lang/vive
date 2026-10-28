#!/usr/bin/env python3
"""Qualify the pilot's accepted and admitted wrong-policy controls first."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from grader import ACCOUNTING, HERE, ROOT, VECTOR, grade


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    path = out / 'qualification.json'
    record = dict(status='running', core_tools_built_from=args.core_tools_built_from,
                  accepted=[], mutants=[], release_controls=[])
    def state():
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=ROOT, capture_output=True, check=True)
        return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    def save():
        temp = path.with_suffix('.tmp')
        temp.write_text(json.dumps(record, indent=2)+'\n')
        temp.replace(path)
    save()
    try:
        record['source_start'] = state()
        subprocess.run(['git', 'diff', '--exit-code', args.core_tools_built_from, '--', 'core'], cwd=ROOT, check=True)
        tasks = json.loads((HERE / 'tasks.json').read_text())['tasks']
        for task in tasks:
            for language in ('surface', 'core'):
                name = task['id']
                source_path = (ACCOUNTING / 'shared' / (name+'.vive') if language == 'surface' else
                               VECTOR / 'core-direct.vive' if name == 'application' else
                               ACCOUNTING / 'core' / (name+'.vive'))
                source = source_path.read_text()
                if language == 'core':
                    source = re.sub(r'(?m)^import \S*owned_vector\.vive$', 'import library.vive', source)
                label = name+'-'+language
                result = grade(task, language, source, out / label, args.lake)
                record['accepted'].append(dict(label=label, source=source, grade=result,
                    normalization='Core fixture import path only; model submissions are never rewritten'))
                save()
                assert result['accepted'], (label, result['feedback'])
                if language == 'surface':
                    before, after = {
                        'application': ('total = total + Total(value);', 'total = total + 0;'),
                        'probe': ('value = item;', 'value = 0;'),
                        'larger_roundtrip': ('if first < second', 'if first < first'),
                    }[name]
                else:
                    before, after = {
                        'application': ('select.eq head drained 0 item head', 'set head 0'),
                        'probe': ('set tag 0', 'set value 0\n  set tag 0'),
                        'larger_roundtrip': ('select.lt chosen first second second first', 'set chosen first'),
                    }[name]
                mutations = [('wrong-value', before, after)]
                if name == 'probe':
                    before, after = ('v.acquire(capacity)', 'v.acquire(0)') if language == 'surface' else (
                        'call vector_init<word> vec capacity', 'set capacity 0\n  call vector_init<word> vec capacity')
                    mutations.append(('wrong-allocation', before, after))
                for mutation, before, after in mutations:
                    assert source.count(before) == 1, (label, before)
                    mutant = source.replace(before, after)
                    result = grade(task, language, mutant, out / (label+'-'+mutation), args.lake)
                    record['mutants'].append(dict(label=label+'-'+mutation, source=mutant, grade=result))
                    save()
                    assert not result['accepted'] and result['stage'] == 'reference', (label, mutation, result['feedback'])
                    assert 'expected' in result['feedback'] and 'observed' in result['feedback']
                    assert all(c['exit_code'] == 0 and not c['timed_out'] for c in result['commands'])
                print(label, 'accepted and wrong-policy controls detected', flush=True)
        task = next(task for task in tasks if task['id'] == 'larger_roundtrip')
        source = (HERE / 'controls/core-wrapper.vive').read_text()
        assert not re.search(r'\bdrop\s+\w+', source)
        result = grade(task, 'core', source, out / 'release-wrapper', args.lake)
        record['release_controls'].append(dict(label='release-wrapper', task=task['id'],
            language='core', source=source, grade=result,
            provenance='Core-authored review witness retained unchanged; not a model submission'))
        save()
        assert result['accepted'], result['feedback']
        print('wrapper-only release accepted', flush=True)
        record['source_end'] = state()
        assert record['source_start'] == record['source_end']
        record['status'] = 'passed'
    except Exception as error:
        record.update(status='failed', error=str(error))
        raise
    finally:
        save()


if __name__ == '__main__':
    main()
