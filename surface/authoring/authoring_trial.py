# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Public scripted Surface controls only. Not S3, a model trial or a Core comparison."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import tiktoken

from syntax_trial import FORWARD, MAX, UPDATE


# Explicit and compact are both executable Surface, not alternative grammars.
# The same broken file starts every repair. Input 4 distinguishes it from the goal.
TASKS = {
    'update': ('Increment a local copy of n:word by one through step(x, delta). Refuse overflow.',
               UPDATE, UPDATE.replace('x = step(x, 1)', 'x .= step(1)'),
               UPDATE.replace('step(x, 1)', 'step(x, 2)'), 5, 6),
    'override': ('Build Input(3, 99). Call add with its base and the caller limit:word. Refuse overflow.',
                 FORWARD.replace('..packet, limit: limit', 'packet.base, limit'), FORWARD,
                 FORWARD.replace('..packet, limit: limit', 'packet.base, packet.limit'), 7, 102),
}
INSTRUCTIONS = {
    'familiar': 'Submit the complete file with explicit calls and arguments.',
    'compact': 'Submit the complete file using .= for receiver updates or ..record with a named override.',
    'structured': 'Use the compact body via edit inspect and edit apply. Generate the enclosing file if absent.',
}
FILE = 'main.vive'


def serialize(value):
    return json.dumps(value, separators=(',', ':'), ensure_ascii=False)


def costs(enc, events, source):
    # Separate message boundaries. The final source is a second measure, not
    # an extra submission on top of the requests and the verification read.
    stages = {}
    for event in events:
        counts = stages.setdefault(event['stage'], dict(request=0, response=0))
        for side in counts:
            if side in event:
                counts[side] += len(enc.encode_ordinary(serialize(event[side])))
    return dict(stages=stages, total=sum(sum(row.values()) for row in stages.values()),
                final_source=len(enc.encode_ordinary(source)))


def replay(vive, work, encoders, name, task, phase, mode):
    goal, explicit, compact, broken, answer, wrong = task
    target = explicit if mode == 'familiar' else compact
    path = work / FILE
    repair = phase == 'repair'
    if repair:
        path.write_bytes(broken.encode())
    prompt = dict(task=phase, entry='main', goal=goal, instructions=INSTRUCTIONS[mode])
    if repair:
        prompt['source'] = broken
    events = [dict(stage='task', request=prompt)]

    def call(stage, *args, write=None, status=0):
        # One request contains the command and every file the author sends
        # with it, including the generated scaffold and any rejected body.
        request = dict(argv=['vive', *args])
        if write:
            file, text = write
            request['files'] = {file: text}
            (work / file).write_bytes(text.encode())
        proc = subprocess.run([vive, *args], cwd=work, capture_output=True, text=True, timeout=30)
        response = dict(exit=proc.returncode, stdout=proc.stdout, stderr=proc.stderr)
        events.append(dict(stage=stage, request=request, response=response))
        if proc.returncode != status:
            raise ValueError(f'{name}/{phase}/{mode} {args}: {response}')
        return proc.stderr if status else proc.stdout

    guide = json.loads(call('guide', 'guide', 'syntax', '--json'))
    if guide['topic'] != 'syntax':
        raise ValueError(guide)
    if repair:
        witness = json.loads(call('query', 'run', FILE, '--entry', 'main', '--inputs', '4'))
        if witness != dict(status='ok', result=wrong):
            raise ValueError(f'{name}: expected the broken result {wrong}, got {witness}')

    structured = mode == 'structured'
    if structured:
        # A body editor cannot create a declaration. Charge all helpers, the
        # header and a temporary body, rather than providing a free skeleton.
        header = target[:target.index('\n', target.index('pub fn main(')) + 1]
        initial = broken if repair else header + '  return 0\n'
        call('schema', 'edit', '--help')
        before = json.loads(call('query', 'edit', 'inspect', FILE, '--entry', 'main',
                                 write=None if repair else (FILE, initial)))
        if before['core_admission'] != 'checked' or header + before['body'] + '\n' != initial:
            raise ValueError(before)

    # Generation is first-pass. Every repair first proposes the same unbound
    # return value, then retries without dropping the rejected exchange.
    attempts = []
    if repair:
        attempts.append(('rejected', target[:target.rindex('  return ')] + '  return missing\n'))
    attempts.append(('accepted', target))
    for stage, source in attempts:
        reject = stage == 'rejected'
        if structured:
            body = source[len(header):-1]
            output = call(stage, 'edit', 'apply', FILE, '--entry', 'main', '--expect', before['revision'],
                          '--body-file', 'body.txt', write=('body.txt', body), status=2 if reject else 0)
            reply = json.loads(output)
            if reject:
                if reply['status'] != 'rejected' or path.read_bytes() != initial.encode():
                    raise ValueError(f'rejection did not preserve the source: {reply}')
            elif reply['status'] != 'applied' or reply['core_admission'] != 'checked':
                raise ValueError(reply)
        else:
            output = call(stage, 'check', FILE, write=(FILE, source), status=1 if reject else 0)
        if reject and 'missing' not in output:
            raise ValueError(f'expected an unbound name diagnostic: {output}')

    final = path.read_bytes().decode()
    events.append(dict(stage='verify', request=dict(read=FILE), response=final))
    if final != target:
        raise ValueError(f'{name}/{phase}/{mode}: unexpected final bytes {final!r}')
    for value, expected in [('4', answer), (MAX, None)]:
        probe = json.loads(call('verify', 'opt', 'probe', FILE, 'main', '--', value))
        want = dict(status='err' if expected is None else 'ok', result=expected)
        if probe['match'] is not True or probe['reference'] != want or probe['native'] != want:
            raise ValueError(f'{name}/{phase}/{mode}({value}): expected {want}, got {probe}')
    return {enc.name: costs(enc, events, final) for enc in encoders}, events


def run(vive):
    encoders = [tiktoken.get_encoding(name) for name in ('cl100k_base', 'o200k_base')]
    report = dict(scope=__doc__, version=subprocess.check_output([vive, '--version'], text=True).strip(),
                  tiktoken=tiktoken.__version__,
                  accounting='Cold visible JSON requests and responses, including probe timing fields. '
                             'Final source counted separately. No hidden reasoning or provider framing.',
                  comparison={}, costs={}, transcripts={})
    for name, task in TASKS.items():
        for phase in ('generation', 'repair'):
            rows = report['comparison'][f'{name}/{phase}'] = {}
            for mode in INSTRUCTIONS:
                key = f'{name}/{phase}/{mode}'
                with TemporaryDirectory() as work:
                    tokens, events = replay(vive, Path(work), encoders, name, task, phase, mode)
                rows[mode] = {k: dict(total=v['total'], final_source=v['final_source']) for k, v in tokens.items()}
                report['costs'][key] = tokens
                report['transcripts'][key] = events
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vive', default='vive', help='Vive on PATH or an absolute executable path')
    print(json.dumps(run(parser.parse_args().vive), indent=2))
