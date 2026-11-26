#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Check cached Surface lookup against cold resolution and independent behavior."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

from check_experiments import CORE


@contextmanager
def runner(lean, path, mode):
    with subprocess.Popen([lean, '--run', '--', 'tools/LookupRefresh.lean', path, mode],
                          cwd=CORE, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
        yield p
        p.stdin.close()
        assert p.wait(timeout=10) == 0


def ask(p):
    p.stdin.write('query\n')
    p.stdin.flush()
    text = p.stdout.readline()
    try:
        return json.loads(text)
    except json.JSONDecodeError as error:
        raise AssertionError(text or 'lookup observer closed stdout') from error


def measurement(lean, entry):
    samples = {mode: [] for mode in ('warm', 'cold')}
    for i in range(8):
        for mode in (('cold', 'warm') if i % 2 else ('warm', 'cold')):
            # wait4 accounts for the exact child, not the maximum of prior samples.
            with tempfile.TemporaryFile(mode='w+t') as queries, tempfile.TemporaryFile(mode='w+t') as output:
                queries.write('query\n' * 32)
                queries.seek(0)
                with subprocess.Popen([lean, '--run', '--', 'tools/LookupRefresh.lean', entry, mode],
                                      cwd=CORE, stdin=queries, stdout=output) as process:
                    _, status, usage = os.wait4(process.pid, 0)
                    process.returncode = os.waitstatus_to_exitcode(status)
                    assert process.returncode == 0, process.returncode
                output.seek(0)
                rows = [json.loads(line) for line in output]
            assert len(rows) == 32 and all(r['execution'] == {'status': 'ok', 'value': 29} for r in rows)
            assert sum(r['reused'] for r in rows) == (31 if mode == 'warm' else 0)
            samples[mode].append((usage.ru_utime + usage.ru_stime, usage.ru_maxrss))
    for mode, values in samples.items():
        cpu, memory = map(statistics.median, zip(*values))
        print(f'{mode}: 8 process samples x 32 queries; median CPU {cpu:.3f}s, peak RSS {memory:.0f} KiB')


def check(lean, tmp):
    entry, a, b, side = (tmp / name for name in ('entry.vive', 'a.vive', 'b.vive', 'side.vive'))

    def caller(target):
        entry.write_text(f'module entry;\nimport {target} as p;\nimport side as s;\n'
                         'pub run() -> s.N { return p.pick(); }\n')

    def provider(procedure=''):
        b.write_text('module b;\nimport side as s;\n' + procedure)

    def member(value, public=True):
        prefix = 'pub ' if public else '    '
        return f'{prefix}pick() -> s.N {{ return {value}; }}\n'

    side_source = 'module side;\npub domain N = 0..127;\n'

    caller('a')
    a.write_text('module a;\nimport side as s;\n')
    provider()
    side.write_text(side_source)
    with runner(lean, entry, 'warm') as warm, runner(lean, entry, 'cold') as cold:
        def lookup(target, state, *, reused=False, value=None, line=3):
            seen, fresh = ask(warm), ask(cold)
            assert seen.get('status') == 'observed' and seen['reused'] is reused, seen
            assert seen | {'reused': False} == fresh, (seen, fresh)
            dep, evidence, executed = (seen[name] for name in ('dependency', 'lookup', 'execution'))
            assert dep['target'] == target and dep['targetPath'] == str(tmp / (target + '.vive')), dep
            assert dep['caller'] == str(entry) and dep['line'] == 4 and dep['column'] == 27, dep
            assert dep['localDecl'] is None and evidence['status'] == state, seen
            if state == 'absent':
                assert evidence['origin'] is None and dep['member'] is None, evidence
                assert executed['status'] == 'rejected' and executed['diagnostic'] == evidence['diagnostic'], seen
                assert evidence['diagnostic']['code'] == 'S_VISIBILITY' and f"module '{target}'" in evidence['diagnostic']['message']
            else:
                origin = evidence['origin']
                assert origin['label'] == target + '.vive' and origin['line'] == line, origin
                assert origin['column'] == 5 and origin['kind'] == 'function', origin
                assert origin['isPublic'] == (state == 'resolved'), origin
                if state == 'private':
                    assert executed['status'] == 'rejected' and executed['diagnostic'] == evidence['diagnostic'], seen
                    assert evidence['diagnostic']['code'] == 'S_VISIBILITY' and 'private' in evidence['diagnostic']['message'], seen
                else:
                    assert evidence['name'] == target + '.pick' and executed == {'status': 'ok', 'value': value}, seen
            return seen

        def incomplete(reason):
            seen = ask(warm)
            assert seen == ask(cold) and seen['status'] == 'rejected', seen
            assert seen['diagnostic']['code'] == 'S_IMPORT' and reason in seen['diagnostic']['message'], seen

        lookup('a', 'absent')
        lookup('a', 'absent', reused=True)
        caller('b')
        lookup('b', 'absent')
        lookup('b', 'absent', reused=True)
        a.write_text('module a;\nimport side as s;\n' + member(90)) # Old route no longer watched.
        lookup('b', 'absent', reused=True)
        provider(member(17))
        lookup('b', 'resolved', value=17)
        caller('a')
        lookup('a', 'resolved', value=90)
        caller('b')
        lookup('b', 'resolved', value=17)
        caller('a')
        lookup('a', 'resolved', value=90)
        caller('b')
        lookup('b', 'resolved', value=17)
        provider()
        lookup('b', 'absent')
        provider(member(99, public=False))
        lookup('b', 'private')
        lookup('b', 'private', reused=True)
        provider(member(17))
        initial = lookup('b', 'resolved', value=17)
        provider(member(29))
        later = lookup('b', 'resolved', reused=True, value=29)
        assert initial['lookup'] == later['lookup'] and initial['dependency'] == later['dependency']
        provider('\n' + member(29))
        lookup('b', 'resolved', value=29, line=4)
        provider(member(29))
        lookup('b', 'resolved', value=29)
        side.write_text(side_source + 'pub stray() -> N { return 4; }\n')
        lookup('b', 'resolved', reused=True, value=29)
        b.unlink()
        incomplete('cannot read module b.vive')
        provider(member(29))
        lookup('b', 'resolved', value=29)
        provider('import entry as e;\n')
        incomplete('cyclic module imports')
        provider(member(29))
        lookup('b', 'resolved', value=29)
        provider()
        lookup('b', 'absent')
    print('Surface lookup: 23 cold/warm comparisons with independent route, visibility, origins and execution')
    provider(member(29))
    mixed = tmp / 'mixed'
    mixed.mkdir()
    mixed_entry = mixed / 'entry.vive'
    mixed_entry.write_text('module entry;\nimport place as p;\n'
                           'pub domain Word = 0..18446744073709551615;\n'
                           'pub run() -> Word { return p.pick(); }\n')
    (mixed / 'place.vive').write_text('module place;\n'
                                    'pub fn pick() -> answer:word { answer = 41; }\n')
    result = subprocess.run([lean, '--run', '--', 'tools/LookupRefresh.lean', 'priority', entry, mixed_entry],
                            cwd=CORE, text=True, capture_output=True, check=True, timeout=30)
    priority = json.loads(result.stdout)
    assert priority['without']['name'] == 'b.pick' and priority['without']['origin']['kind'] == 'function', priority
    assert priority['reused'] == [False, True, False] and priority['restored'] == priority['without'], priority
    selected = priority['with']
    assert selected == dict(name='$call_5_entry_9_p_2e_pick', kind='framed-projection', scope='entry',
                            scopePath=str(mixed_entry), providerPath=str(mixed / 'place.vive'),
                            line=2, isPublic=False), priority
    print('Surface priority: adding and removing a real caller-local projection invalidates the receipt')
    measurement(lean, entry)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -B check_lookup_refresh.py LEAN (assertions enabled)')
    with tempfile.TemporaryDirectory(prefix='vive-lookup-refresh-') as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory).resolve())
