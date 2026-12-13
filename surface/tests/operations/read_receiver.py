"""Run the scripted read protocol through Reference and the independent allocation observer."""
import json
import os
from pathlib import Path
import shlex
import subprocess

from surface.tools.json_wire import encode

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / 'core'
PROTOCOL = CORE / 'bench/resource/owned-read/protocol.vive'


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def edit_procedure(text, name, change):
    start = text.index('proc ' + name + '(')
    end = text.index('\nend', start)
    return text[:start] + change(text[start:end]) + text[end:]


def ignore_generation(provider, name):
    return edit_procedure(provider, name, lambda s: replace_once(s, '  call matches p n else wrong\n', ''))


def write_pair(out, provider, client):
    path = out / 'protocol.vive'
    path.write_text(provider)
    (out / 'client.vive').write_text(client)
    return path


def compile_host(path, entry, symbol, observer):
    out = path.parent
    with (out / 'generated.c').open('w') as code:
        subprocess.run([CORE / '.lake/build/bin/nativeC', 'export', path, entry, symbol],
                       check=True, stdout=code)
    host = out / 'host'
    subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', *shlex.split(os.environ.get('CFLAGS', '-O2')),
                    '-I', CORE / 'runtime', '-I', out, observer, '-o', host], check=True)
    return host


def replay(out, provider, client, symbol, observer, corpus, cases, different=()):
    out.mkdir(parents=True)
    path = write_pair(out, provider, client)
    host = compile_host(path, 'fixture_observe', symbol, observer)
    rows = [c['inputs'] if 'inputs' in c else [c['generation'], c['stale']] for c in cases]
    calls = [dict(operation='run', path=str(path), entry='fixture_observe',
                  inputs=encode(row), observationOnly=True) for row in rows]
    replies = subprocess.check_output([ROOT / 'vive', 'serve'], text=True,
                                     input=''.join(json.dumps(call) + '\n' for call in calls))
    (out / 'reference.jsonl').write_text(replies)
    mismatches = []
    with (out / 'native.jsonl').open('w') as output:
        for case, row, line in zip(cases, rows, replies.splitlines(), strict=True):
            observed = json.loads(line)['result']['observation']
            assert observed['status'] == 'ok', (out, row, observed)
            words = list(map(int, observed['result']))
            if words != case['words']:
                mismatches.append(case['id'])
            for denied, expected in enumerate([dict(ok=True, words=words, **corpus['allocation_allowed']),
                                               corpus['allocation_denied']]):
                response = subprocess.check_output([host, *map(str, row), str(denied)], text=True)
                output.write(response)
                assert json.loads(response) == expected, (out, row, response, expected)
    assert mismatches == list(different), (out, mismatches, different)
    return len(rows)
