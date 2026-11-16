"""Bounded real-provider B01–B03 qualification plus request/worker-budget controls."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True
from installation import HERE, FREEZE, capture, git, blob, write, require
from integrity import expected_dependencies, verify_dependencies, corruption_controls

ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'AGENTS.md').is_file() and (p / 'surface/vive').is_file())
INSTALLATION = 'eff28c08313aff05e133bcaa17e673047f3c84f8'
KINDS = dict(zip(('open-err', 'open-ok', 'count-preheader', 'shadow-continue', 'read-err-retained',
                 'read-ok-retained', 'close-ok-consumed', 'close-err-consumed', 'idle-while-continue',
                 'idle-return', 'relay-return'), ('return', 'bind', 'for', 'continue', 'match', 'assign',
                 'return', 'return', 'continue', 'return', 'return')))


def same(a, b, message):
    if type(a) is bytes or type(b) is bytes:
        require(type(a) is bytes and type(b) is bytes and a == b, message); return
    require(json.dumps(a, sort_keys=True, allow_nan=False) == json.dumps(b, sort_keys=True, allow_nan=False), message)


def selection(oracle, name):
    row = oracle['selections'][name]; fn = oracle['functions'][row['function']]
    return dict(function=fn['ordinal'], function_span=fn['name_span'], statement=row['statement'], head_span=row['head_span'])


def verify_facts(facts, state, oracle, source):
    def function(name):
        row = oracle['functions'][name]
        return dict(file=str(source), ordinal=row['ordinal'], name_span=row['name_span'], name=name)
    def binding(name):
        row = oracle['bindings'][name]
        return dict(function=function(row['function']), ordinal=row['ordinal'], name_span=row['span'],
                    name=row['name'], type=row['type'], mode='edit' if row.get('role') == 'edit-input' else None)
    name = state['select']; selected = oracle['selections'][name]
    expected = dict(status='collected-internal', site=dict(function=function(selected['function']),
        ordinal=selected['statement'], head_span=selected['head_span'], kind=KINDS[name]),
        live=[binding(k) for k in state['live']], function_return_requires=[binding(k) for k in state['function_return_requires']],
        name_resolution={k: binding(v) for k, v in state.get('name_resolution', {}).items()},
        trap_duty=[dict(item, owner=binding(item['owner'])) for item in state['trap_duty']], loop=None,
        return_contract={'Result': ['Total', 'Code']}, domains=dict(Code=[0,63], Total=[0,255]),
        core_admission='not-run', boundary='Internal observation only; source/provider/compiler/query freshness and public reply budgets unbound.')
    labels = list(dict.fromkeys([*state['live'], *state['function_return_requires']]))
    if state['loop'] is not None:
        loop = oracle['loops'][state['loop']]
        expected['loop'] = dict(site=dict(function=function(loop['function']), ordinal=loop['statement'],
            head_span=loop['head_span'], kind=loop['kind']), kind=loop['kind'], entry_requires=[binding(k) for k in loop['entry_requires']])
        labels = list(dict.fromkeys([*labels, *loop['entry_requires']]))
        if loop['kind'] == 'for': expected['domains']['Count'] = [0,3]
    labels = list(dict.fromkeys([*labels, *state.get('name_resolution', {}).values()]))
    expected['bindings'] = [binding(k) for k in labels]
    same(facts, expected, 'full literal facts/site/Binding/loop/authority mismatch')


def scenarios(oracle, bridge):
    lines = oracle['fixtures']['client.vive']; result = []
    for provider in ('ordinary', 'retained'):
        for state in bridge['source_oracle']['expected_states']:
            result.append((provider + '-' + state['id'], provider, lines, selection(oracle, state['select']), {}, ('ok', state)))
    groups = {group['id']: group for group in bridge['groups']}
    for row in groups['B02']['variants']:
        changed = list(lines); edit = row['source_edit']
        if 'insert_before_line' in edit: changed.insert(edit['insert_before_line']-1, edit['text'])
        elif 'replace_line' in edit: changed[edit['replace_line']-1] = edit['text']
        else: changed = [line.replace(*edit['replace_all']) for line in changed]
        result.append((row['id'], row['provider'], changed, selection(oracle, row.get('select', 'open-ok')), {}, ('source', row['expected_code'])))
    ambiguous = oracle['ambiguous_origin'][0]; picked = ambiguous['select']
    result.append(('G01', 'ordinary', [*lines[:10], *ambiguous['tail_lines']], dict(function=picked['function_ordinal'],
        function_span=picked['function_name_span'], statement=picked['statement'], head_span=picked['head_span']), {}, ('unavailable', 'ambiguous-origin')))
    for name, site, alter, reason in [
        ('display-only', 'shadow-continue', lambda s: dict(function='run', owner='h'), 'selection-schema'),
        ('wrong-ordinal', 'shadow-continue', lambda s: dict(s, statement=s['statement']+1), 'selection'),
        ('wrong-span', 'relay-return', lambda s: dict(s, head_span=[52,3,52,10]), 'selection'),
        ('after-state', 'open-ok', lambda s: dict(s, phase='after'), 'selection-schema')]:
        result.append((name, 'ordinary', lines, alter(selection(oracle, site)), {}, ('unavailable', reason)))
    for i, row in enumerate(groups['B14']['variants']):
        reason = 'unavailable-budget' if i < 3 else 'limit-schema'
        result.append(('budget-' + str(i), 'ordinary', lines, selection(oracle, row['select']), dict(limits=row['limits']), ('unavailable', reason)))
    for key, value in [('unknown', 0), ('experimental_nested', True), ('experimental_lexical', True),
                       ('experimental_failure_scopes', True), ('experimental_module_failure_scopes', True),
                       ('interface', {}), ('engine', 'interpreted'), ('callback', 'not-executable'), ('limits', {'unknown': 0})]:
        result.append(('request-' + key, 'ordinary', lines, selection(oracle, 'open-ok'), {key: value},
                       ('unavailable', 'limit-schema' if key == 'limits' else 'request-schema')))
    require(len(result) == len({r[0] for r in result}) == 45, 'changed bounded worker inventory')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('artifact', 'build-record', 'output'): parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    for name in ('ordinary-provider', 'retained-provider'): parser.add_argument('--' + name, type=Path)
    args = parser.parse_args(); out = args.output.absolute()
    require(Path(__file__).resolve() == ROOT / HERE / 'check.py', 'promote the reviewed receiver before running')
    require(out.resolve() == out and not out.exists(), 'use a new canonical output directory'); out.mkdir(mode=0o700)
    guarded = [HERE, 'surface/tools/captured_loader.py', 'surface/tools/sealed_query.py', 'surface/tools/checked_snapshot.py',
               'surface/tests/context/captured-compiler/compiler-inventory.json', 'surface/tests/context/custody/oracle.json']
    def guard():
        same(git(ROOT, 'rev-parse', 'HEAD').decode().strip(), args.source_revision, 'HEAD changed')
        same(git(ROOT, 'status', '--porcelain', '--', *guarded), b'', 'dirty receiver/input source')
    guard(); installed, metadata = capture(ROOT, INSTALLATION, out)
    raw = git(ROOT, 'show', FREEZE + ':' + HERE + 'oracle.json'); bridge = json.loads(raw)
    original = bridge['source_oracle']; raw_source = git(ROOT, 'show', original['git'] + ':' + original['path'])
    require(blob(raw_source) == original['blob'] == '3857e3ecd3d5bc88ff81efbd748c2cdad16d137f', 'wrong original literal oracle')
    oracle = json.loads(raw_source); (out / 'bridge-oracle.json').write_bytes(raw); (out / 'source-oracle.json').write_bytes(raw_source)
    providers = {}; originals = {}
    for kind in ('ordinary', 'retained'):
        expected = git(ROOT, 'show', INSTALLATION + ':' + bridge['providers'][kind])
        saved = out / (kind + '.vive'); saved.write_bytes(expected)
        path = (getattr(args, kind + '_provider') or saved).resolve(strict=True)
        same(path.read_bytes(), expected, 'actual provider differs from frozen Git source')
        providers[kind] = path; originals[path] = expected
    artifact, record = args.artifact.resolve(strict=True), args.build_record.resolve(strict=True)
    approval = bridge['providers']['artifact']; require(artifact.stat().st_size == approval['bytes'], 'wrong approved artifact size')
    require(blob(artifact.read_bytes()) == approval['blob'] and blob(record.read_bytes()) == approval['record_blob'], 'wrong artifact/record')
    report = dict(status='running', source_revision=args.source_revision, installation=metadata, actors=[], first_failure=None,
        scopes=['B01', 'B02', 'B03', 'B13-request-shape-only', 'B14-worker-limits-only'],
        limits='No mutation/fault/race hooks. max_reply_utf8_bytes is rejected as unknown, not framing exhaustion. '
               'Worker streams only; no separate inner-query process trace. No public facts/edit/client Core/native/cost claim.')
    def save(): write(out / 'report.json', report)
    save(); positives = {}
    bundle = json.loads((installed / 'bundle.json').read_text())
    try:
        for label, kind, lines, selected, extra, expected in scenarios(oracle, bridge):
            guard()
            for path, raw_provider in originals.items(): same(path.read_bytes(), raw_provider, 'provider changed between actors')
            directory = out / label; directory.mkdir(); source = directory / 'client.vive'
            source.write_bytes(('\n'.join(lines) + '\n').encode('utf-8'))
            request = dict(schema='internal-captured-bridge-request/1', source=str(source), provider=str(providers[kind]),
                           artifact=str(artifact), build_record=str(record), selection=selected, **extra)
            write(directory / 'request.json', request)
            command = [sys.executable, '-I', '-S', '-B', *(['-O'] if sys.flags.optimize else []),
                       str(installed / 'captured_loader.py'), str(installed / 'profile.json'), str(installed / 'bundle.json'), str(directory / 'request.json')]
            actor = dict(label=label, argv=command, cwd=str(ROOT), environment=dict(LC_ALL='C', TZ='UTC'), outcome='attempted')
            report['actors'].append(actor); write(directory / 'process.json', actor); save()
            try:
                process = subprocess.run(command, cwd=ROOT, env=actor['environment'], capture_output=True, timeout=600)
            except BaseException as error:
                (directory / 'stdout.bin').write_bytes(getattr(error, 'stdout', b'') or b'')
                (directory / 'stderr.bin').write_bytes(getattr(error, 'stderr', b'') or b'')
                actor.update(outcome=type(error).__name__); write(directory / 'process.json', actor); save(); raise
            (directory / 'stdout.bin').write_bytes(process.stdout); (directory / 'stderr.bin').write_bytes(process.stderr)
            actor.update(outcome='completed', returncode=process.returncode); write(directory / 'process.json', actor); save()
            require(process.returncode == 0 and not process.stderr and process.stdout.endswith(b'\n') and
                    process.stdout.count(b'\n') == 1 and len(process.stdout) <= 16384, 'worker process/frame failed')
            reply = json.loads(process.stdout); same(reply['installation'], metadata['installation'], 'wrong captured installation')
            same((reply['status'], reply['configured_members']), ('ok', 38), 'wrong captured profile'); result = reply['result']
            same(result['core_admission'], 'not-run', 'provider query became client Core admission')
            if expected[0] == 'ok':
                same(result['status'], 'collected-internal-captured-bridge', 'real bridge did not collect')
                require(result['public_basis'] is False and 'custody_basis' not in result, 'invented public basis')
                verify_facts(result['facts'], expected[1], oracle, source)
                dep = result['dependencies']; same(dep['capture']['installation'], metadata['installation'], 'wrong descriptor installation')
                same(dep['selection'], selected, 'wrong descriptor selection'); same(dep['anchor'], str(directory), 'wrong library anchor')
                same(dep['source']['canonical_entry'], str(source), 'wrong Source target'); same(dep['query']['checked_queries'], 2, 'missing two-query path')
                same(dep['provider']['canonical_entry'], str(providers[kind]), 'wrong declaring provider')
                expected_dep = expected_dependencies(request, metadata, bundle, retained=kind == 'retained')
                verify_dependencies(dep, expected_dep)
                if kind == 'ordinary':
                    positives[expected[1]['id']] = dict(facts=result['facts'], dependencies=dep,
                        expected_dependencies=expected_dep, source=source)
            else:
                require(not {'facts', 'dependencies', 'descriptor'}.intersection(result), 'partial facts/descriptor on failure')
                if expected[0] == 'source':
                    same(result['status'], 'source-rejected', 'wrong Source refusal status'); diagnostic = result['diagnostic']
                    same(diagnostic['code'], expected[1], 'wrong normal Source code')
                    require({'code', 'message', 'line', 'column'} <= set(diagnostic) <= {'code', 'message', 'line', 'column', 'source'}
                        and type(diagnostic['message']) is str and all(type(diagnostic[k]) is int and diagnostic[k] > 0 for k in ('line', 'column')), 'wrong Diagnostic.record shape')
                else: same((result['status'], result['reason']), expected, 'wrong unavailable cause')
            guard(); actor['validated'] = True; save()
        require(len(report['actors']) == 45 and all(a.get('validated') is True for a in report['actors']), 'incomplete receiver')
        states = {state['id']: state for state in bridge['source_oracle']['expected_states']}
        report['receiver_corruptions_detected'] = corruption_controls(positives, oracle, states, verify_facts)
        report.update(status='passed-real-captured-bridge-basic', positive_requests=22, positive_checked_query_calls_reported=44)
        save()
    except BaseException as error:
        report.update(status='failed', first_failure=dict(type=type(error).__name__, message=str(error))); save(); raise


if __name__ == '__main__': main()
