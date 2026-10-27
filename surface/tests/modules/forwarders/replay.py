#!/usr/bin/env python3
"""Qualify static forwarding against frozen literal and shared-policy oracles."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
STUDY = ROOT/'surface/authoring/modules/forwarders'
POLICY = STUDY.parent/'outcome-reuse'
sys.path.insert(0, str(ROOT))
from surface.compiler.modules import load
from surface.tests.propagation.transport import caller

PROFILES = {'O0': ['-O0'], 'O2': ['-O2'],
    'sanitized': ['-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer']}


def reference_inputs(cases):
    return [','.join(map(str, case['inputs'])) if case['inputs'] else '-' for case in cases]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('lake', 'cc', 'core-tools-built-from'):
        parser.add_argument('--'+name, required=True)
    for name in ('artifacts', 'report'):
        parser.add_argument('--'+name, type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = shutil.which(args.cc)
    env = {**os.environ, 'PATH': str(lake.parent)+os.pathsep+os.environ['PATH']}
    holdouts = json.loads((HERE/'cases.json').read_text())
    asymmetric = json.loads((HERE/'asymmetric.json').read_text())
    policy = json.loads((POLICY/'cases.json').read_text())
    assert len(holdouts['cases']) == 33 and len(policy['cases']) == 192
    report = dict(status='running', passed=False, freeze_commit='c3152cf0',
        diagnostic_correction='61b4fed4', asymmetric_freeze='39b56f0e',
        core_tools_built_from=args.core_tools_built_from,
        reference={}, native={}, apis={}, rejections=[], controls=[], commands=[])

    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        temporary = args.report.with_suffix('.tmp')
        temporary.write_text(json.dumps(report, indent=2)+'\n'); temporary.replace(args.report)

    def run(label, argv, code=0):
        argv = list(map(str, argv))
        result = subprocess.run(argv, cwd=CORE, env=env, text=True,
                                capture_output=True, timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout)
        (out/(label+'.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label, argv=argv, exit_code=result.returncode))
        if label.endswith('-sanitized-observe') and result.stderr:
            raise RuntimeError(f'{label}: sanitizer diagnostic: {result.stderr[-1800:]}')
        if result.returncode != code:
            raise RuntimeError(f'{label}: exit {result.returncode}: {result.stderr[-1800:]}')
        return result.stdout

    def state():
        assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=ROOT).returncode == 0, \
            'commit tracked changes before qualification'
        def git(*argv):
            return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()
        return dict(commit=git('rev-parse', 'HEAD'), tree=git('rev-parse', 'HEAD^{tree}'), tracked_clean=True)

    def emit(label, source, entry, strategy):
        path = out/(label+'.vive')
        run(label+'-emit', [ROOT/'surface/vive', 'emit-core-export', source, '--entry', entry,
            '--calls', strategy, '--output', path, '--map', out/(label+'.map.json')])
        run(label+'-check', [CORE/'.lake/build/bin/vive', 'check', path])
        return path

    def reference(label, path, cases):
        text = run(label+'-reference', [lake, 'env', 'lean', '--run',
            ROOT/'surface/tests/results/Reference.lean', path, 'surface_export',
            *reference_inputs(cases)])
        return [json.loads(line) for line in text.splitlines()]

    def native(label, path, dimensions, cases, flags):
        source = out/(label+'.c'); adapter = out/(label+'-caller.c'); binary = out/(label+'.bin')
        source.write_text(run(label+'-export', [CORE/'.lake/build/bin/nativeC', 'export',
            path, 'surface_export', 'vive_outcome']))
        adapter.write_text(caller(*dimensions))
        run(label+'-cc', [cc, '-std=c11', *flags, '-I', CORE/'runtime', source, adapter, '-o', binary])
        text = run(label+'-observe', [binary, *[','.join(map(str, c['inputs'])) for c in cases]])
        return [json.loads(line) for line in text.splitlines()]

    def expected(cases):
        return [dict(inputs=c['inputs'], ok=c['expected']['status']=='returned',
                     words=c['expected']['words'], fault=None) for c in cases]

    def qualify(label, source, entry, dimensions, cases):
        for strategy in ('inline', 'shared'):
            name = label+'-'+strategy; path = emit(name, source, entry, strategy)
            modeled = reference(name, path, cases)
            assert modeled == expected(cases), (name, modeled, expected(cases))
            report['reference'][name] = [dict(id=c['id'], observed=o) for c, o in zip(cases, modeled)]
            for profile, flags in PROFILES.items():
                observed = native(name+'-'+profile, path, dimensions, cases, flags)
                assert observed == expected(cases), (name, profile, observed, expected(cases))
                report['native'][name+'-'+profile] = [dict(id=c['id'], observed=o) for c,o in zip(cases, observed)]
            save()

    save()
    try:
        report['source_state_start'] = state()
        report['compiler'] = run('cc-version', [cc, '--version']).splitlines()[0]
        report['source_paths'] = [p.relative_to(ROOT).as_posix() for p in sorted({
            HERE/'replay.py', HERE/'cases.json', HERE/'asymmetric.json', HERE/'rejections.json',
            *HERE.glob('*.vive'), *STUDY.glob('*/*.txt'), POLICY/'cases.json',
            *(POLICY/'surface-modular').glob('*.vive')})]
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            directory = out/('reject-'+case['id']); directory.mkdir()
            for path in HERE.glob('*.vive'):
                shutil.copy(path, directory/path.name)
            target = directory/case['target']
            target.write_text(target.read_text()+'\n'+case['append'])
            label = 'reject-'+case['id']
            assert run(label, [ROOT/'surface/vive', 'check', directory/'bindings.vive'], code=2) == ''
            record = json.loads((out/(label+'.stderr')).read_text())['diagnostic']
            assert record['code'] == case['diagnostic'] and record['source'] == case['target'], record
            report['rejections'].append(dict(id=case['id'], observed=record))
        save()
        for arm in ('qualified-name', 'direct-name'):
            directory = out/arm; directory.mkdir()
            shutil.copy(POLICY/'surface-modular/policy.vive', directory/'policy.vive')
            for client in range(1, 9):
                source = directory/f'client{client}.vive'
                source.write_bytes((STUDY/arm/f'client{client}.txt').read_bytes())
                contract = load(source).api()
                assert contract == load(POLICY/'surface-modular'/source.name).api()
                report['apis'][f'{arm}-{client}'] = contract
                cases = [c for c in policy['cases'] if c['client']==client]
                qualify(f'{arm}-{client}', source, 'run',
                        [policy['input_arity'], policy['output_width']], cases)
        for corpus, sources in ((holdouts, ('bindings', 'explicit')),
                                (asymmetric, ('asymmetric', 'asymmetric_explicit'))):
            for source_name in sources:
                source = HERE/(source_name+'.vive'); contract = load(source).api()
                assert contract['functions'] == corpus['api_contracts']
                report['apis'][source_name] = contract
                for entry, dimensions in corpus['dimensions'].items():
                    cases = [c for c in corpus['cases'] if c['entry']==entry]
                    qualify(source_name+'-'+entry, source, entry, dimensions, cases)
        changed = out/'wrong-literal'; changed.mkdir()
        for path in HERE.glob('*.vive'):
            shutil.copy(path, changed/path.name)
        source = changed/'bindings.vive'; text = source.read_text()
        assert text.count('pub plus = c.add(delta:1);') == 1
        source.write_text(text.replace('pub plus = c.add(delta:1);', 'pub plus = c.add(delta:2);'))
        assert load(source).api() == load(HERE/'bindings.vive').api()
        case = next(c for c in holdouts['cases'] if c['id']=='plus-0')
        for strategy in ('inline', 'shared'):
            label = 'wrong-literal-'+strategy; path = emit(label, source, 'plus', strategy)
            modeled = reference(label, path, [case])
            observed = native(label, path, [1, 1], [case], ['-O2'])
            wrong = [dict(inputs=[0], ok=True, words=[2], fault=None)]
            assert modeled == observed == wrong and observed != expected([case])
            report['controls'].append(dict(id=label, admitted=True, detected=True,
                unchanged_api=True, case=case['id'], reference=modeled, native=observed))
        for mutation in asymmetric['mutation_controls']:
            directory = out/mutation['id']; directory.mkdir()
            for path in HERE.glob('*.vive'):
                shutil.copy(path, directory/path.name)
            source = directory/'asymmetric.vive'; original = source.read_text()
            old, new = mutation['replace']; assert original.count(old) == 1
            source.write_text(original.replace(old, new))
            assert load(source).api() == load(HERE/'asymmetric.vive').api()
            case = next(c for c in asymmetric['cases'] if c['id']==mutation['case'])
            dimensions = asymmetric['dimensions'][mutation['entry']]
            for strategy in ('inline', 'shared'):
                label = mutation['id']+'-'+strategy
                path = emit(label, source, mutation['entry'], strategy)
                modeled = reference(label, path, [case])
                observed = native(label, path, dimensions, [case], ['-O2'])
                wrong = [dict(inputs=case['inputs'], ok=True, words=mutation['mutant_words'], fault=None)]
                assert modeled == observed == wrong and observed != expected([case])
                report['controls'].append(dict(id=label, admitted=True, detected=True,
                    unchanged_api=True, case=case['id'], reference=modeled, native=observed))
        report['source_state_end'] = state()
        assert report['source_state_start'] == report['source_state_end'], 'qualification source changed'
        report.update(status='passed', passed=True,
            reference_observations=sum(map(len, report['reference'].values())),
            native_observations=sum(map(len, report['native'].values())),
            limitations=['Finite development fixtures, not a universal native correctness proof.',
                'No timing, binary-size or whole-agent token-efficiency measurement.',
                'Literal mutation observations are separate from the positive case totals.'])
        save()
        print(f"PASS: {report['reference_observations']} reference / {report['native_observations']} native observations")
        return 0
    except Exception as error:
        report.update(status='failed', error=str(error)); save(); print('FAIL:', error)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
