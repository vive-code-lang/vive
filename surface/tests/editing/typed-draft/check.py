#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Run the frozen scalar draft controls, and optionally the matched model cohort."""
import argparse
import hashlib
import json
from itertools import chain
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tools import edit, native_frontend, provider_snapshot, resource_edit, typed_draft

MODEL = 'claude-sonnet-4-6'
SYSTEM = ('You are repairing a program in Vive Surface. No tools are available. '
          'Output exactly one unmarked complete brace-delimited function body. '
          'Do not emit a code fence, signature, explanation or report of testing.')
USAGE_FIELDS = ('input_tokens', 'cache_creation_input_tokens', 'cache_read_input_tokens', 'output_tokens')
TRIAL_CONTROLS = {
    'nominal-offset': ('Output(value)+1', 'Output(value)'),
    'branch-focus': ('-n /* ; } */', 'n'),
    'trap-window': ('((x-3)+3)-1', 'x-1'),
}
BOUNDS = {
    'nominal': [0, 9], 'exact-focus': [0, 9], 'intermediate-trap': [-3, 3],
    'nominal-offset': [0, 12], 'branch-focus': [-4, 4], 'trap-window': [-4, 4],
}


def original_body(case):
    return case['prefix'] + case['payload'] + case['suffix']


def preview(case, source, revision):
    return typed_draft.preview(source, case['entry'], case['line'], case['column'], expected=revision)


def oracle(case):
    # Exhaustive, independent expectations over these three trial domains.
    if case['id'] == 'nominal-offset':
        return [([fallback, value], value+1 if value < 12 else None)
                for fallback in range(13) for value in range(13)]
    if case['id'] == 'branch-focus':
        return [([first, n], -n if first else n) for first in (False, True) for n in range(-4, 5)]
    return case['observations']


def observe(path, case):
    rows = oracle(case)
    for args, expected in rows:
        actual = native_frontend.request('run', path=str(path), entry=case['entry'], inputs=args)['observation']
        want = dict(status='trap') if expected is None else dict(status='ok', value=expected)
        value_type = type(actual.get('value'))
        if actual != want or (expected is not None and value_type is not type(expected)):
            return dict(result='behavior', inputs=args, expected=want, actual=actual)
    return dict(result='accepted', observations=len(rows))


def grade(path, case, revision, body):
    """The ordinary writer is the only writer; independent fixtures grade its result."""
    initial = path.read_bytes()
    try:
        applied = edit.apply(path, case['entry'], revision, body)
    except (edit.EditError, native_frontend.Diagnostic) as error:
        assert path.read_bytes() == initial, (case['id'], error.code)
        return dict(result=error.code, diagnostic=error.message if isinstance(error, native_frontend.Diagnostic)
                    else str(error))
    assert applied['status'] == 'applied', applied
    original = original_body(case)
    assert case['source'].count(original) == 1, case['id']
    actual = path.read_bytes()
    assert actual == case['source'].replace(original, body, 1).encode('utf-8'), case['id']
    source = actual.decode('utf-8')
    offset = case['source'].index(original)
    start, end = offset+len(case['prefix']), offset+len(body)-len(case['suffix'])
    if not body.startswith(case['prefix']) or not body.endswith(case['suffix']) or end <= start:
        return dict(result='focus', diagnostic='changed bytes outside the selected return payload')
    # Lex the complete applied source, not an isolated candidate. A comment may
    # not swallow the frozen terminator or use a later delimiter as its replacement.
    assert case['suffix'].startswith(';')
    lines = edit.SourceLines(source)
    tokens = native_frontend.request('lex', path=str(path), source=source)
    marks = {lines.starts[t['line']-1]+t['column']-1: t['text'] for t in tokens}
    if marks.get(end) != ';' or any(t in (';', '{', '}') for i, t in marks.items() if start <= i < end):
        return dict(result='focus', diagnostic='the selected payload must keep its authored terminator')
    return observe(path, case)


def refused(code, operation):
    try:
        operation()
    except (edit.EditError, native_frontend.Diagnostic) as error:
        assert error.code == code, (error.code, code, str(error))
    else:
        raise AssertionError(f'expected {code}')


def validate_preview(case, path, inspected):
    before = path.read_bytes()
    row = preview(case, path, inspected['revision'])
    start, stop = row['focus']['offsets']
    assert case['source'].count(original_body(case)) == 1, case['id']
    independent = case['source'].index(original_body(case)) + len(case['prefix'])
    assert (start, stop) == (independent, independent + len(case['payload'])), (case['id'], row)
    assert path.read_text()[start:stop] == row['focus']['original'] == case['payload'], (case['id'], row)
    assert row['obligation'] == dict(kind='fill-scalar-return', nominal=case['type'],
                                    bounds=BOUNDS[case['id']]), (case['id'], row)
    assert row['status'] == 'incomplete', (case['id'], row)
    assert row['core_admission'] == 'not-run' and row['revision'] == inspected['revision'], (case['id'], row)
    assert path.read_bytes() == before, case['id']
    return row


def provider_staleness(directory, lake):
    origin = HERE.parent / 'provider-snapshot' / 'fixtures'
    files = directory / 'provider'
    shutil.copytree(origin, files)
    path, provider = files / 'client.vive', files / 'provider.vive'
    before = path.read_bytes()
    first = provider_snapshot.capture(provider, lake=lake)
    ordinary = resource_edit.inspect(path, 'choose', provider, lake=lake)
    row = typed_draft.preview(path, 'choose', 8, 29, provider=provider, lake=lake,
                              expected=ordinary['revision'])
    assert row['obligation']['nominal'] == 'Seed' and row['focus']['original'] == 'seed', row
    assert row['revision_scope'] == 'surface-source-graph-and-core-provider-closure', row
    positive = resource_edit.apply(path, 'choose', row['revision'], '{ return Seed(3); }', provider, lake=lake)
    assert positive['status'] == 'applied' and 'return Seed(3);' in path.read_text(), positive
    path.write_bytes(before)
    text = provider.read_text()
    assert text.count('set value 0') == 1
    provider.write_text(text.replace('set value 0', 'set value 1'))
    second = provider_snapshot.capture(provider, lake=lake)
    assert first.interface == second.interface and first.revision != second.revision
    refused('E_STALE', lambda: typed_draft.preview(path, 'choose', 8, 29, provider=provider, lake=lake,
                                                 expected=row['revision']))
    refused('E_STALE', lambda: resource_edit.apply(path, 'choose', row['revision'], '{ return Seed(3); }',
                                                 provider, lake=lake))
    assert path.read_bytes() == before
    fresh = typed_draft.preview(path, 'choose', 8, 29, provider=provider, lake=lake)
    assert fresh['obligation'] == row['obligation'] and fresh['revision'] != row['revision']


def qualify(packet, directory, lake):
    preview_count = accepted = rejected = observations = 0
    for case in chain(packet['controls'], packet['trial']):
        path = directory / (case['id'] + '.vive')
        expected = {tuple(args): want for args, want in oracle(case)}
        assert all(tuple(args) in expected and expected[tuple(args)] == want
                   for args, want in case['observations']), case['id']
        source = case['source'].encode('utf-8')
        path.write_bytes(source)
        inspected = edit.inspect(path, case['entry'])
        validate_preview(case, path, inspected)
        preview_count += 1
        positives, negatives = case.get('accept', []), case.get('reject', [])
        if case['id'] in TRIAL_CONTROLS:
            correct, wrong = TRIAL_CONTROLS[case['id']]
            positives = [case['prefix']+correct+case['suffix']]
            negatives = [(case['prefix']+wrong+case['suffix'], 'behavior')]
        for body in positives:
            path.write_bytes(source)
            result = grade(path, case, inspected['revision'], body)
            assert result['result'] == 'accepted', (case['id'], result)
            accepted += 1
            observations += result['observations']
        for body, expectation in negatives:
            path.write_bytes(source)
            result = grade(path, case, inspected['revision'], body)
            assert result['result'] == expectation, (case['id'], result, expectation)
            rejected += 1
        if case['id'] == 'exact-focus':
            path.write_bytes(source)
            refused('E_DRAFT_FOCUS', lambda: typed_draft.preview(path, case['entry'], case['line'], case['column']-1))
            later = typed_draft.preview(path, case['entry'], 5, 3)
            assert later['focus']['original'] == case['payload'], later
            assert later['focus']['offsets'][0] == case['source'].rindex(case['payload']), later
            path.write_bytes(source + b'// unchanged API, new source\n')
            refused('E_STALE', lambda: preview(case, path, inspected['revision']))
    boolean = directory / 'bool.vive'
    boolean.write_bytes(b'module bool_focus;\npub run(b:Bool)->Bool { return !b; }\n')
    row = typed_draft.preview(boolean, 'run', 2, 25)
    assert row['obligation'] == dict(kind='fill-scalar-return', nominal='Bool', bounds=None), row
    assert row['focus']['original'] == '!b', row
    excluded = directory / 'record.vive'
    excluded.write_bytes(b'module record_focus;\npub record Pair { flag:Bool; }\npub run(p:Pair)->Pair { return p; }\n')
    refused('E_DRAFT_TYPE', lambda: typed_draft.preview(excluded, 'run', 3, 25))
    rejected_graph = directory / 'ill-typed.vive'
    rejected_graph.write_bytes(b'module rejected;\npub run(b:Bool)->Bool { return missing; }\n')
    refused('S_NAME', lambda: typed_draft.preview(rejected_graph, 'run', 2, 25))
    provider_staleness(directory, lake)
    return dict(preview_rows=preview_count, equivalent_repairs=accepted, accepted_observations=observations,
                refused_repairs=rejected, provider_same_interface_staleness=True)


def request_model(cli, prompt, directory, *, system=SYSTEM):
    argv = [cli, '-p', '--model', MODEL, '--effort', 'low', '--tools', '', '--strict-mcp-config',
            '--mcp-config', '{"mcpServers":{}}', '--safe-mode', '--no-session-persistence', '--output-format',
            'json', '--system-prompt', system, '--max-budget-usd', '0.50', '--no-chrome']
    started = monotonic()
    try:
        proc = subprocess.run(argv, cwd=directory, input=prompt, encoding='utf-8', capture_output=True, timeout=45)
    except subprocess.TimeoutExpired:
        return dict(status='timeout', seconds=monotonic()-started, usage=None, reported_cost_usd=None)
    try:
        reply = json.loads(proc.stdout)
        if type(reply) is not dict:
            raise ValueError('provider reply must be an object')
    except ValueError:
        return dict(status='invalid-envelope', exit_code=proc.returncode,
                    seconds=monotonic()-started, usage=None, reported_cost_usd=None)
    raw = reply.get('usage')
    usage = ({k: raw[k] for k in USAGE_FIELDS}
             if isinstance(raw, dict) and all(type(raw.get(k)) is int and raw[k] >= 0 for k in USAGE_FIELDS)
             else None)
    response = reply.get('result')
    status = 'provider-error' if proc.returncode or reply.get('is_error') else (
        'ok' if isinstance(response, str) and response.strip() else 'no-response')
    return dict(status=status, exit_code=proc.returncode, seconds=monotonic()-started, usage=usage,
                usage_reported=raw, model_usage=reply.get('modelUsage'), turns=reply.get('num_turns'),
                reported_cost_usd=reply.get('total_cost_usd'), response=response)


def cohort(cases, directory, cli, record, *, system=SYSTEM, submit=grade, language_example=None,
           arithmetic_example=None):
    isolated = directory / 'model-cwd'
    isolated.mkdir()
    pair = ('text', 'typed') if arithmetic_example is None else ('diagnostics', 'arithmetic')
    summary = {arm: dict(tasks=0, accepted=0, accepted_first=0, incomplete=0, requests=0,
                         known_tokens=0, unknown_usage=0, known_cost_usd=0, unknown_cost=0,
                         elapsed_seconds=0) for arm in pair}
    incomplete_pairs = []
    for i, case in enumerate(cases):
        arms = pair if i % 2 == 0 else pair[::-1]
        complete_pair = True
        for arm in arms:
            path = Path(tempfile.mkdtemp(dir=directory)) / 'input.vive'
            source = case['source'].encode('utf-8')
            path.write_bytes(source)
            task_started = monotonic()
            inspected = edit.inspect(path, case['entry'])
            revision = inspected['revision']
            assert inspected['validation'] == 'surface-check-passed', inspected
            prompt = (f'Task: {case["intent"]}\n'
                      f'Edit function {case["entry"]}, return at line {case["line"]}, column {case["column"]}.\n'
                      f'Use checked arithmetic; keep all bytes of the existing body outside that payload.\n'
                      f'Complete current source:\n{case["source"]}')
            if language_example is not None:
                prompt += '\nShared nominal conversion example (not a task):\n' + language_example
            if arm == 'arithmetic':
                prompt += '\nExecuted arithmetic example (not a task):\n' + arithmetic_example
            if arm == 'typed':
                metadata = preview(case, path, revision)
                details = {key: metadata[key] for key in ('focus', 'obligation')}
                prompt += '\nChecked focus preview:\n' + json.dumps(details, ensure_ascii=False, separators=(',', ':')) + '\n'
            identity = dict(task=case['id'], arm=arm)
            retrieval_seconds = monotonic()-task_started
            verdicts = []
            totals = summary[arm]
            for attempt in range(1, 3):
                row = request_model(cli, prompt, isolated, system=system)
                record('response', **identity, attempt=attempt, prompt=prompt, **row)
                totals['requests'] += 1
                if row['usage'] is None:
                    totals['unknown_usage'] += 1
                else:
                    totals['known_tokens'] += sum(row['usage'].values())
                if type(row['reported_cost_usd']) not in (int, float):
                    totals['unknown_cost'] += 1
                else:
                    totals['known_cost_usd'] += row['reported_cost_usd']
                if row['status'] != 'ok':
                    verdicts.append(row['status'])
                    totals['incomplete'] += 1
                    complete_pair = False
                    break
                path.write_bytes(source)  # Restore the same captured bytes for the second attempt.
                started = monotonic()
                verdict = submit(path, case, revision, row['response'].strip())
                record('grade', **identity, attempt=attempt, validation_seconds=monotonic()-started, **verdict)
                verdicts.append(verdict['result'])
                if verdict['result'] == 'accepted':
                    break
                feedback = {'result': 'behavior'} if verdict['result'] == 'behavior' else verdict
                prompt += '\nPrevious submission:\n' + row['response'] + '\nGrade:\n' + json.dumps(feedback) + '\n'
            elapsed = monotonic()-task_started
            success = verdicts[-1] == 'accepted'
            totals['tasks'] += 1
            totals['accepted'] += success
            totals['accepted_first'] += verdicts[0] == 'accepted'
            totals['elapsed_seconds'] += elapsed
            record('task', **identity, retrieval_seconds=retrieval_seconds, elapsed_seconds=elapsed,
                   verdicts=verdicts, accepted=success)
            print(case['id'], arm, verdicts, flush=True)
        if not complete_pair:
            incomplete_pairs.append(case['id'])
    record('summary', treatments=summary, incomplete_pairs=incomplete_pairs, planned_pairs=len(cases))


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', help='pinned Lake for real provider declaration capture')
    parser.add_argument('--surface-compiler', type=Path, help='override the exact Surface executable under test')
    parser.add_argument('--claude', help='explicitly run and meter the three paired model tasks')
    parser.add_argument('--report', type=Path, required=True, help='write a new JSON Lines report outside fixtures')
    options = parser.parse_args()
    if not __debug__ or options.report.exists():
        parser.error('enable assertions and choose a new report path')
    if options.surface_compiler:
        native_frontend.BINARY = options.surface_compiler.resolve(strict=True)
    cli = shutil.which(options.claude) if options.claude else None
    if options.claude and not cli:
        parser.error('Claude executable not found')
    if cli:
        cli = str(Path(cli).absolute())
    cli_version = (subprocess.check_output([cli, '--version'], text=True, timeout=10).strip() if cli else None)
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    data = (HERE / 'cases.json').read_bytes()
    packet = json.loads(data)
    with options.report.open('x') as stream, tempfile.TemporaryDirectory(prefix='vive-typed-draft-') as temp:
        def record(event, **data):
            stream.write(json.dumps(dict(event=event, **data), ensure_ascii=False) + '\n')
            stream.flush()

        record('start', packet_sha256=hashlib.sha256(data).hexdigest(), trial_model=MODEL if cli else None,
               system=SYSTEM if cli else None, source_revision=revision, claude_version=cli_version,
               harness_sha256=digest(Path(__file__)), preview_sha256=digest(Path(typed_draft.__file__)),
               frontend_executable_sha256=digest(native_frontend.BINARY))
        directory = Path(temp)
        try:
            checked = qualify(packet, directory, options.lake)
            record('qualification', **checked)
            print('Typed-draft controls:', json.dumps(checked, sort_keys=True), flush=True)
            if cli:
                cohort(packet['trial'], directory, cli, record)
        except Exception as error:
            record('harness-error', error_type=type(error).__name__, message=str(error))
            raise
        record('complete')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
