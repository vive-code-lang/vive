# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Qualify equal-byte scalar guidance and optionally collect frozen, paired responses."""
import argparse
import itertools
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import monotonic

from check import HERE, MODEL, ROOT, digest, edit, native_frontend, request_model
from check_payloads import ARITHMETIC_PACKET, SYSTEM, qualify, submit

PACKET = HERE / 'matched-cases.json'


def cases(spec):
    for group, entry, args, nominal, payload, intent, good, values in spec['trial']:
        prefix, suffix = '{\n  return ', ';\n}'
        source = f'module trial;\npub domain T = -2..2;\npub {entry}({args}) -> {nominal} ' + prefix + payload + suffix + '\n'
        inputs = itertools.product([False, True], range(-2, 3)) if 'flag:' in args else ((x,) for x in range(-2, 3))
        yield dict(id=entry, group=group, entry=entry, source=source, intent=intent,
                   prefix=prefix, suffix=suffix, payload=payload, line=4, column=3,
                   type=nominal, bounds=None if nominal == 'Bool' else [-2, 2],
                   observations=list(zip(inputs, values, strict=True)),
                   controls=[(good, 'accepted'), ('('+good+')', 'accepted'), (payload, 'behavior'),
                             (good+'; return '+payload, 'E_DRAFT_FOCUS')])


def neutral_check(directory, text):
    path = directory / 'neutral.vive'
    path.write_text(text, encoding='utf-8')
    rows = [('left_value', [-6, 6], -6), ('right_value', [-6, 6], 6),
            ('forward', [0], 0), ('fixed', ['18446744073709551615'], 2)]
    for entry, args, want in rows:
        got = native_frontend.request('run', path=str(path), entry=entry, inputs=args)['observation']
        assert got == dict(status='ok', value=want), (entry, got)
    return len(rows)


def run(trial, shared, examples, directory, cli, record):
    isolated = directory / 'isolated'
    isolated.mkdir()
    for index, case in enumerate(trial):
        arms = list(examples) if index % 2 == 0 else list(reversed(examples))
        for arm in arms:
            path = directory / 'candidate.vive'
            source = case['source']
            path.write_text(source, encoding='utf-8')
            revision = edit.inspect(path, case['entry'])['revision']
            prompt = (f'Task: {case["intent"]}\nEdit {case["entry"]}, return at line 4, column 3.\n'
                      f'Complete current source:\n{source}\nShared conversion example:\n{shared}'
                      f'\nExecuted language example (not a task):\n{examples[arm]}')
            ident = dict(model=MODEL, arm=arm, task=case['id'], group=case['group'])
            for attempt in (1, 2):
                row = request_model(cli, prompt, isolated, system=SYSTEM)
                record('response', **ident, attempt=attempt, prompt=prompt, **row)
                if (row['status'] != 'ok' or set(row.get('model_usage') or {}) != {MODEL}
                        or row['usage'] is None or type(row.get('reported_cost_usd')) not in (float, int)):
                    raise RuntimeError('incomplete response, unexpected model or missing meter; do not replace pair')
                path.write_text(source, encoding='utf-8')
                started = monotonic()
                verdict = submit(path, case, revision, row['response'].strip())
                record('grade', **ident, attempt=attempt, seconds=monotonic()-started, **verdict)
                if verdict['result'] == 'accepted':
                    break
                prompt += '\nPrevious submission:\n' + row['response'] + '\nGrade: ' + verdict['result'] + '\n'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--wheel-compiler', required=True, type=Path)
    p.add_argument('--report', required=True, type=Path)
    p.add_argument('--subscription-only-commit', help='explicit authorization with verified zero overage; full frozen HEAD')
    args = p.parse_args()
    if not __debug__:
        p.error('assertions are required')
    native_frontend.BINARY = args.wheel_compiler.resolve(strict=True)
    native_frontend.INSTALLED = True  # Dispatch the wheel executable as compiler surface serve.
    if digest(native_frontend.BINARY) != '9e5f9d1ffeb3346eeca308a4fa0b1c8cd2c20bd1fec4d8d234051ceee442370f':
        p.error('compiler does not match the registered wheel')
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    cli = None
    if args.subscription_only_commit:
        cli = shutil.which('claude')
        if (head != args.subscription_only_commit or not cli or
                subprocess.check_output(['git', 'status', '--porcelain', '--untracked-files=all'], cwd=ROOT) or
                subprocess.check_output([cli, '--version'], text=True).strip() != '2.1.331 (Claude Code)'):
            p.error('generation requires the frozen clean repository and pinned Claude CLI')
    spec = json.loads(PACKET.read_text())
    prior = json.loads(ARITHMETIC_PACKET.read_text())
    trial = list(cases(spec))
    examples = dict(neutral=spec['neutral_example'], arithmetic=prior['arithmetic_example'])
    assert len({len(s.encode()) for s in examples.values()}) == 1
    with args.report.open('x', encoding='utf-8') as log, tempfile.TemporaryDirectory(prefix='vive-matched-') as d:
        def record(event, **data):
            print(json.dumps(dict(event=event, **data)), file=log, flush=True)
        files = [PACKET, ARITHMETIC_PACKET, Path(__file__), HERE/'check.py', HERE/'check_payloads.py', native_frontend.BINARY]
        record('start', revision=head, pins={f.name: digest(f) for f in files}, model=MODEL if cli else None)
        directory = Path(d)
        summary = qualify(dict(prior, trial=trial), directory)
        summary['neutral_example_observations'] = neutral_check(directory, examples['neutral'])
        record('qualification', **summary)
        print(json.dumps(summary, sort_keys=True), flush=True)
        if cli:
            run(trial, prior['conversion_example'], examples, directory, cli, record)
        record('complete', generated=bool(cli))


if __name__ == '__main__':
    main()
