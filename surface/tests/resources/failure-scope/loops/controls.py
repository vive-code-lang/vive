#!/usr/bin/env python3
"""Qualify ordinary explicit cleanup before experimenting with loop scopes."""
import argparse
from copy import deepcopy
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT / 'core'
BASE = HERE.parents[1] / 'loops'
sys.path.insert(0, str(ROOT))
baseline = importlib.import_module('surface.tests.resources.loops.replay')
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all',
    '-fno-omit-frame-pointer']}


def corpus(suite='baseline'):
    """Join two preimplementation literal tables, without consulting a compiler."""
    original = json.loads((BASE / 'cases.json').read_text())['cases']
    projection = json.loads((HERE / 'cases.json').read_text())['cases']
    assert len(original) == len(projection) == 20
    assert [c['id'] for c in original] == [c['id'] for c in projection]
    assert len({c['id'] for c in original}) == 20
    if suite.startswith('terminal-wrong-'):
        mutations=json.loads((HERE/'terminal-sharing/mutations.json').read_text())
        mutation=next(m for m in mutations['mutants'] if m['suite']==suite)
        result={}
        for policy,rows in corpus(mutation['baseline_suite']).items():
            row=deepcopy(next(r for r in rows if r['id']==mutation['baseline_id']))
            row['intended']=deepcopy(row['expected'])
            assert row['intended']['value']==mutation['intended_value']
            row['id']=mutation['id'];row['expected']['value']=mutation['mutant_value']
            result[policy]=[row]
        return result
    if suite.startswith('terminal-'):
        form={'terminal-narrow':'narrow-after-close','terminal-shadow':'shadowed-total',
            'terminal-nested':'nested-return'}[suite]
        frozen=json.loads((HERE/'terminal-sharing/cases.json').read_text())
        assert len(frozen['cases'])==5 and len({c['id'] for c in frozen['cases']})==5
        base=next(c for c in original if c['id']=='three-reads');rows=[]
        for case in frozen['cases']:
            if case['form']!=form:continue
            row=deepcopy(base);row.update(id=case['id'],inputs=case['inputs'],expected=case['expected'])
            row['provider'].update(case['provider_changes']);rows.append(row)
        return {policy:deepcopy(rows) for policy in ('keep','replace')}
    if suite == 'wrong-break':
        row = deepcopy(next(c for c in original if c['id'] == 'break-preserves-reader'))
        row['intended'] = deepcopy(row['expected'])
        row['expected']['value'] = 5  # Older admitted wrong-break control, not an observed answer.
        return {policy: [deepcopy(row)] for policy in ('keep', 'replace')}
    if suite != 'baseline':
        assert suite == 'malformed-cleanup'
        indexed = {c['id']: c for c in original}
        neighbors = json.loads((HERE / 'malformed-cleanup.json').read_text())['cases']
        assert len(neighbors) == len({c['id'] for c in neighbors}) == 4
        rows = []
        for neighbor in neighbors:
            case = deepcopy(indexed[neighbor['baseline_id']])
            case.update(id=neighbor['id'], expected=deepcopy(neighbor['expected']))
            case['provider'].update(neighbor['provider_changes'])
            rows.append(case)
        return {policy: deepcopy(rows) for policy in ('keep', 'replace')}
    result = {}
    for policy in ('keep', 'replace'):
        rows = []
        for case, selection in zip(original, projection):
            row = deepcopy(case)
            chosen = selection[policy]
            physical = {k: deepcopy(v) for k, v in case['expected'].items()
                        if k in ('events', 'finalizations', 'live', 'output_unchanged')}
            if chosen == ['trap']:
                assert case['expected']['status'] == 'trap'
                physical['status'] = 'trap'
            else:
                assert len(chosen) == 2 and chosen[0] in ('ok', 'err')
                assert type(chosen[1]) is int
                physical.update(status='returned', variant='Ok' if chosen[0] == 'ok' else 'Err')
                physical['value' if chosen[0] == 'ok' else 'error'] = chosen[1]
            row['expected'] = physical
            rows.append(row)
        result[policy] = rows
    return result


def reference_expected(case):
    e = case['expected']
    returned = e['status'] == 'returned'
    words = ([0, e['value']] if e.get('variant') == 'Ok' else [1, e['error']]) if returned else []
    return dict(inputs=case['inputs'], ok=returned, words=words, fault=None)


def inputs(case):
    p = case['provider']
    return [*case['inputs'], *(int(p[k]) for k in (
        'open_refused', 'open_code', 'read_error_at', 'read_code', 'close_refused', 'close_code')),
        len(p['bytes']), *(p['bytes'] + [0] * (3 - len(p['bytes'])))]


def scope_source(policy, suite):
    if suite.startswith('terminal-wrong-'):
        mutation=next(m for m in json.loads((HERE/'terminal-sharing/mutations.json').read_text())['mutants'] if m['suite']==suite)
        text=scope_source(policy,mutation['baseline_suite'])
        assert text.count(mutation['before'])==1
        return text.replace(mutation['before'],mutation['after'])
    text = (HERE / 'reader.vive.in').read_text().replace('@POLICY@', policy)
    if suite=='terminal-narrow':text=text.replace('return Ok(total);','return Ok(Total(Small(value)));')
    elif suite=='terminal-shadow':text=text.replace('if mode==4 && i==2 {','if mode==4 && i==2 { total:Total:=7;')
    elif suite=='terminal-nested':text=(HERE/'terminal-sharing/nested.vive.in').read_text().replace('@POLICY@',policy)
    if suite == 'wrong-break':
        old = 'if mode==3 && i==2 { break; }'
        assert text.count(old) == 1
        text = text.replace(old, 'if mode==3 && i==2 { total=total+Total(v); break; }')
    return text


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake', type=Path, required=True)
    p.add_argument('--core-tools-built-from', required=True)
    p.add_argument('--artifacts', type=Path, required=True)
    p.add_argument('--cc', default='clang-18')
    p.add_argument('--source-suite', choices=('baseline', 'malformed-cleanup', 'wrong-break',
        'terminal-narrow','terminal-shadow','terminal-nested','terminal-wrong-shadow','terminal-wrong-nested'), default='baseline')
    p.add_argument('--experimental-scope', action='store_true', help='qualify the separate internal loop probe')
    p.add_argument('--share-terminals', action='store_true')
    p.add_argument('--normal-scope', action='store_true', help='qualify the separate normal loop admission path')
    p.add_argument('--admitted-explicit', action='store_true',
        help='run the unchanged explicit baseline after normal marked-loop admission')
    args = p.parse_args()
    if args.admitted_explicit and (args.normal_scope or args.experimental_scope or args.share_terminals
            or args.source_suite != 'baseline'):
        p.error('admitted explicit control requires only the baseline suite')
    if args.normal_scope and (args.experimental_scope or args.share_terminals):
        p.error('normal scope uses the public loader without internal flags')
    if args.source_suite == 'wrong-break' and not (args.experimental_scope or args.normal_scope):
        p.error('the later wrong-break holdout requires --experimental-scope')
    if (args.share_terminals or args.source_suite.startswith('terminal-')) and not (args.experimental_scope or args.normal_scope):
        p.error('terminal-sharing controls require --experimental-scope')
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    pin = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    built = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git', 'diff', built, pin, '--', 'core'], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--', 'core',
        'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT)), str(BASE.relative_to(ROOT))],
        cwd=ROOT, text=True).strip()
    data = dict(status='running', source_revision=pin, core_tools_built_from=built, source_dirty=False,
        route='ordinary-explicit-reader-policy-controls-v1', commands=[], runs=[], controls=[],
        reference_observations=0, native_observations=0,
        oracle_freezes=dict(reader='bc8d751', scalar_policies='170ad41e', explicit_sources='a03c7cd6'),
        scope='Ordinary explicit cleanup controls before loop failure expansion; actual CLI/Core and separate scripted Reference/real-file native execution. No new loop admission, OS-fault cleanup, async or token result.')
    if args.source_suite != 'baseline':
        data['source_suite'] = args.source_suite
    if args.source_suite == 'malformed-cleanup':
        data['oracle_freezes']['malformed_cleanup'] = '6f107211'
    if args.source_suite.startswith('terminal-'):
        data['oracle_freezes']['terminal_sharing']='a07b9a09'
    if args.source_suite.startswith('terminal-wrong-'):
        data['oracle_freezes']['wrong_tail_mutations']='b8509526'
    if args.experimental_scope:
        data.update(route='internal-retained-reader-loop-scope-v1', surface=[],
            scope='Internal standalone scope expansion through a separate process, actual Core admission, scripted Reference and real-file native execution. Normal marked loops still refuse; no public loop, OS-fault cleanup, async or token claim.')
    if args.share_terminals:
        data['route']='internal-shared-reader-loop-scope-v1'
        data['terminal_sharing']=True
    if args.normal_scope:
        data.update(route='normal-retained-reader-loop-scope-v1',normal_admission=True,surface=[],
            scope='Actual normal loader/API/emission through Core admission, scripted Reference and physical native files; bounded standalone profile only.')
    if args.admitted_explicit:
        data.update(normal_gate='admitted',
            scope='Unchanged explicit source controls after marked-loop admission; actual Core, scripted Reference and physical native files. No token or deployment claim.')
    def norm(s):
        return str(s).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
    def save():
        tmp = out / 'report.tmp'
        tmp.write_text(json.dumps(data, indent=2) + '\n')
        tmp.replace(out / 'report.json')
    def run(label, argv, *, cwd=ROOT, expected=0, emission=False):
        try:
            observed = subprocess.run(list(map(str, argv)), cwd=cwd, text=True, capture_output=True,
                timeout=180, env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1',
                                 'UBSAN_OPTIONS': 'halt_on_error=1'})
        except subprocess.TimeoutExpired:
            data['commands'].append(dict(label=label, argv=[norm(x) for x in argv], outcome='timeout'))
            save()
            raise
        row = dict(label=label, argv=[norm(x) for x in argv], cwd=norm(cwd),
                   exit_code=observed.returncode, stderr=norm(observed.stderr))
        row.update(stdout_bytes=len(observed.stdout.encode())) if emission else row.update(stdout=norm(observed.stdout))
        data['commands'].append(row)
        save()
        assert observed.returncode == expected, (label, observed.stdout, observed.stderr)
        assert (not observed.stderr) if expected == 0 else (not observed.stdout and observed.stderr)
        return observed.stdout if expected == 0 else observed.stderr
    def emit(label, source, provider, strategy, entry, directory):
        program = directory / (label + '.vive')
        if args.experimental_scope:
            interface = directory / (label + '.interface.json')
            interface.write_text(run(label + '-declarations', [CORE / '.lake/build/bin/declarations', provider]))
            reply = json.loads(run(label + '-emit', [sys.executable, HERE / 'emit.py', source,
                '--provider', provider, '--interface', interface,
                '--calls', strategy, '--entry', entry,*(['--share-terminals'] if args.share_terminals else []),'--output', program]))
            assert reply['status'] == 'experimental-loop-emission'
            assert reply['report']['loop_scope'] and not reply['report']['public_admission']
            assert reply['report']['ordinary_custody_rechecked']
            assert reply['source'] == source.read_text()
            assert json.loads(program.with_suffix('.map.json').read_text()) == reply['mappings']
            assert reply['mappings'] and all(m['source'] == source.name for m in reply['mappings'])
            data['surface'].append(dict(label=label, strategy=strategy, entry=entry,
                                       path=norm(source), **reply))
            save()
        else:
            if args.normal_scope:
                reply=run(label+'-api',[ROOT/'surface/vive','api',source,'--entry',entry,
                    '--core-library',provider,'--core-query','compiled','--lake',lake])
            run(label + '-emit', [ROOT / 'surface/vive', 'emit-core-export', source,
                '--core-library', provider, '--core-query', 'compiled', '--lake', lake,
                '--calls', strategy, '--entry', entry,
                *(['--map',program.with_suffix('.map.json')] if args.normal_scope else []),'--output', program])
            if args.normal_scope:
                mappings=json.loads(program.with_suffix('.map.json').read_text())
                data['surface'].append(dict(label=label,strategy=strategy,entry=entry,path=norm(source),
                    source=source.read_text(),api=json.loads(reply),mappings=mappings))
                save()
        run(label + '-check', [CORE / '.lake/build/bin/vive', 'check', program])
        return program
    save()
    try:
        run('compiler-version', [args.cc, '--version'])
        run('lean-version', [lake, 'env', 'lean', '--version'], cwd=CORE)
        cases = corpus(args.source_suite)
        # Historical receivers preserve the closed gate. Later explicit controls
        # check the admitted gate without changing the source they execute.
        admitted_gate = args.normal_scope or args.admitted_explicit
        for policy in cases:
            source = out / ('marked-' + policy + '.surface.vive')
            source.write_text(scope_source(policy, args.source_suite))
            admission = json.loads(run(('normal-admitted-' if admitted_gate else 'normal-closed-') + policy, [ROOT / 'surface/vive',
                'check', source, '--core-library', BASE / 'provider.vive', '--core-query',
                'compiled', '--lake', lake], expected=0 if admitted_gate else 2))
            if admitted_gate:assert admission['status']=='checked'
            else:
                diagnostic=admission['diagnostic'];assert diagnostic['code']=='S_SCOPE' and 'loops' in diagnostic['message']
        for policy, rows in cases.items():
            source = HERE / ('manual-' + policy + '.vive')
            if args.experimental_scope or args.normal_scope:
                source = out / ('marked-' + policy + '.surface.vive')
            for strategy in ('inline', 'shared'):
                prefix = policy + '-' + strategy
                for case in rows:
                    label = prefix + '-' + case['id']
                    directory = out / 'reference' / label
                    directory.mkdir(parents=True)
                    provider = directory / 'provider.vive'
                    provider.write_text(baseline.model(case))
                    program = emit(label, source, provider, strategy, case['entry'], directory)
                    observed = json.loads(run(label + '-reference', [lake, 'env', 'lean', '--run',
                        ROOT / 'surface/tests/results/Reference.lean', program, 'surface_export',
                        ','.join(map(str, case['inputs']))], cwd=CORE))
                    assert observed == reference_expected(case), (label, observed, reference_expected(case))
                    data['runs'].append(dict(receiver='reference', policy=policy, strategy=strategy,
                        case=case['id'], observed=observed))
                    data['reference_observations'] += 1
                    save()
                for entry in ('run', 'early'):
                    if not any(c['entry'] == entry for c in rows):
                        continue
                    directory = out / 'native' / (prefix + '-' + entry)
                    directory.mkdir(parents=True)
                    label = prefix + '-' + entry
                    program = emit(label, source, BASE / 'provider.vive', strategy, entry, directory)
                    c = directory / 'generated.c'
                    c.write_text(run(label + '-export', [CORE / '.lake/build/bin/nativeC', 'export',
                        program, 'surface_export', 'vive_loop', '--trust-foreign-module',
                        BASE / 'provider.vive'], emission=True))
                    for mode, flags in MODES.items():
                        binary = directory / mode
                        run(label + '-' + mode + '-build', [args.cc, '-std=c11', *flags,
                            '-I', CORE / 'runtime', c, HERE / 'observer.c', '-o', binary])
                        for case in rows:
                            if case['entry'] != entry:
                                continue
                            name = prefix + '-' + mode + '-' + case['id']
                            observed = json.loads(run(name, [binary, *inputs(case)]))
                            assert observed == case['expected'], (name, observed, case['expected'])
                            data['runs'].append(dict(receiver='native', policy=policy,
                                strategy=strategy, mode=mode, case=case['id'], observed=observed))
                            data['native_observations'] += 1
                        save()
        # Both alternatives really admit and run; identical custody cannot excuse
        # selecting the wrong ordinary error when the two finalizers disagree.
        for strategy in ('inline', 'shared'):
            for mode in MODES:
                if args.source_suite != 'baseline':
                    continue
                selected = [r for r in data['runs'] if r['receiver'] == 'native'
                    and r['strategy'] == strategy and r['mode'] == mode
                    and r['case'] == 'read-and-close-errors']
                keep, replace = [next(r['observed'] for r in selected if r['policy'] == policy)
                                 for policy in ('keep', 'replace')]
                assert keep['error'] == 0 and replace['error'] == 9
                assert keep['events'] == replace['events'] and keep['finalizations'] == replace['finalizations'] == 1
                assert keep['live'] == replace['live'] == 0
                data['controls'].append(dict(strategy=strategy, mode=mode,
                    id='opposite-policy', admitted=True, detected=True, keep=keep, replace=replace))
        total = sum(map(len, cases.values())) * 2
        if args.source_suite == 'wrong-break':
            for row in data['runs']:
                if row['receiver'] != 'native':
                    continue
                intended = cases[row['policy']][0]['intended']
                assert row['observed']['value'] == 5 and intended['value'] == 2
                assert {k:v for k,v in row['observed'].items() if k != 'value'} == {
                    k:v for k,v in intended.items() if k != 'value'}
                data['controls'].append(dict(id='include-value-after-break', policy=row['policy'],
                    strategy=row['strategy'], mode=row['mode'], admitted=True, detected=True,
                    intended=intended, observed=row['observed']))
        if args.source_suite.startswith('terminal-wrong-'):
            for row in data['runs']:
                if row['receiver']!='native':continue
                case=cases[row['policy']][0];intended=case['intended'];observed=row['observed']
                assert observed['value']!=intended['value']
                assert {k:v for k,v in observed.items() if k!='value'}=={k:v for k,v in intended.items() if k!='value'}
                data['controls'].append(dict(id=args.source_suite,policy=row['policy'],strategy=row['strategy'],
                    mode=row['mode'],admitted=True,detected=True,intended=intended,observed=observed))
        assert data['reference_observations'] == total and data['native_observations'] == total * 3
        data['status'] = 'passed'
        save()
        subject = 'normal scope' if args.normal_scope else 'internal scope' if args.experimental_scope else 'explicit'
        boundary='normal bounded loops admitted' if admitted_gate else 'normal loops refused'
        print(f'PASS: {subject} {args.source_suite} controls {total} Reference / {total * 3} native observations; {boundary}')
    except BaseException:
        data['status'] = 'failed'
        save()
        raise


if __name__ == '__main__':
    main()
