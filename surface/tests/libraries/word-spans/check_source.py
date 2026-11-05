#!/usr/bin/env python3
"""Record a frozen word-span Source admission phase without enabling features."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--phase', choices=('baseline', 'candidate'), required=True)
    parser.add_argument('--source-freeze', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--baseline', type=Path, help='passing baseline report required for candidate preservation checks')
    args = parser.parse_args()
    if args.phase == 'candidate' and not args.baseline:
        parser.error('--phase candidate requires --baseline')
    out, lake = args.artifacts.resolve(), args.lake.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    revision, freeze, build = (git('rev-parse', item) for item in ('HEAD', args.source_freeze, args.core_tools_built_from))
    report = dict(status='running', phase=args.phase, source_revision=revision, source_freeze=freeze,
        core_tools_built_from=build, commands=[], cases=[], core_admissions=0,
        source_runtime_execution=False, native_execution=False, raw_controls=[],
        target_qualification='not-run;standalone/grouped refusal cases have a separate release gate',
        limits='Selected Source check/API/emission and actual emitted-Core admission only. '
               'No source/reference/native runtime,normal context/editor or freshness qualification.')

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        path = out/'report.tmp'; path.write_text(norm(json.dumps(report, indent=2))+'\n')
        path.replace(out/'report.json')

    def unchanged():
        require(git('rev-parse', 'HEAD') == revision, 'HEAD changed during admission receiver')
        require(not git('status', '--porcelain', '--', 'core', 'surface/compiler', 'surface/tools', 'surface/vive',
                        *[str((HERE/name).relative_to(ROOT)) for name in
                          ('check_source.py', 'source-cases.json', 'provider.vive')]), 'guarded sources dirty')

    def run(label, argv, expected=0):
        result = subprocess.run(list(map(str, argv)), cwd=ROOT, text=True, capture_output=True, timeout=180)
        report['commands'].append(dict(label=label, argv=list(map(norm, argv)), returncode=result.returncode,
                                       stdout=norm(result.stdout), stderr=norm(result.stderr))); save()
        require(result.returncode == expected, label+': '+str(result.returncode)+' '+result.stderr[-2000:])
        require(not result.stderr if expected == 0 else not result.stdout, label+': wrong output stream')
        return result.stdout if expected == 0 else result.stderr

    save()
    try:
        unchanged(); require(not git('diff', build, revision, '--', 'core'), 'Core differs from tool build')
        path = HERE/'source-cases.json'
        for name in ('source-cases.json', 'provider.vive'):
            frozen_path = HERE/name
            require(subprocess.check_output(['git', 'show', freeze+':'+frozen_path.relative_to(ROOT).as_posix()],
                cwd=ROOT) == frozen_path.read_bytes(), 'changed Source/provider fixture freeze: '+name)
        contract = json.loads(path.read_text())
        jobs = [(case, False) for case in contract['cases']]
        jobs += [(case, True) for case in contract['cases'] if case.get('check_again_with_unused_provider')]
        job_ids = {case['id']+('-unused-provider' if unused else '') for case, unused in jobs}
        raw_ids = {case['id']+('-unused-provider' if unused else '') for case, unused in jobs
                   if case['candidate']['status'] == 'checked' and
                   case.get('expected_check_profile', case.get('expected_profile')) == 'scalar-0-readonly-words'}
        require(len(job_ids) == len(jobs), 'duplicate Source job')
        baseline, baseline_raw = {}, {}
        if args.baseline:
            prior = json.loads(args.baseline.read_text())
            require(prior['status'] == 'passed-baseline-admission-only' and prior['phase'] == 'baseline'
                    and prior['source_freeze'] == freeze,
                    'baseline does not qualify the same Source freeze')
            baseline = {r['id']: r for r in prior['cases']}
            baseline_raw = {r['id']: r for r in prior['raw_controls']}
            require(len(baseline) == len(prior['cases']) == len(jobs) and set(baseline) == job_ids,
                    'baseline has duplicate/missing Source jobs')
            require(len(baseline_raw) == len(prior['raw_controls']) == len(raw_ids) and set(baseline_raw) == raw_ids,
                    'baseline has duplicate/missing raw controls')
            for case, unused in jobs:
                id = case['id']+('-unused-provider' if unused else '')
                require(baseline[id]['expected'] == case['baseline'] and
                        baseline[id]['check']['status'] == case['baseline']['status'], 'baseline case status changed')
                if case['baseline'].get('code'):
                    require(baseline[id]['check']['diagnostic']['code'] == case['baseline']['code'],
                            'baseline diagnostic changed')
                require(len(baseline[id]['products']) == (2 if case['baseline']['status'] == 'checked' else 0),
                        'baseline product count changed')
        run('provider-admit', [CORE/'.lake/build/bin/vive', 'check', HERE/'provider.vive'])
        current = {}
        for original_case, unused_provider in jobs:
            unchanged()
            case = dict(original_case)
            if unused_provider:
                case['id'] += '-unused-provider'
            directory = out/case['id']; directory.mkdir()
            for name, text in case['files'].items():
                target = directory/name
                require(target.resolve().is_relative_to(directory), 'fixture path escapes case')
                target.parent.mkdir(parents=True, exist_ok=True); target.write_text(text)
            source = directory/'source.vive'
            provider = HERE/'provider.vive' if case['provider'] or unused_provider else None
            if 'provider_src' in case:
                provider = directory/'core-provider.vive'; provider.write_text(case['provider_src'])
                run(case['id']+'-provider-admit', [CORE/'.lake/build/bin/vive', 'check', provider])
            common = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake] if provider else []
            expected = case[args.phase]
            admitted = expected['status'] == 'checked'
            answer = json.loads(run(case['id']+'-check', [sys.executable, ROOT/'surface/vive', 'check', source, *common],
                                    0 if admitted else 2))
            require(answer['status'] == expected['status'], case['id']+': wrong admission')
            if not admitted and 'code' in expected:
                require(answer['diagnostic']['code'] == expected['code'], case['id']+': wrong Source diagnostic')
            if admitted:
                check_profile = case.get('expected_check_profile', case.get('expected_profile'))
                if check_profile:
                    require(answer['profile'] == check_profile, case['id']+': wrong whole-check profile')
                api = json.loads(run(case['id']+'-api', [sys.executable, ROOT/'surface/vive', 'api', source,
                                     '--entry', case.get('entry', 'run'), *common]))
                if case.get('expected_profile'):
                    require(api['profile'] == case['expected_profile'], case['id']+': wrong selected API profile')
            else:
                api = None
            products = []
            for strategy in ('inline', 'shared'):
                product, mapping = directory/(strategy+'.vive'), directory/(strategy+'.map.json')
                reply = run(case['id']+'-'+strategy, [sys.executable, ROOT/'surface/vive', 'emit-core-export', source,
                    '--entry', case.get('entry', 'run'), '--calls', strategy, '--output', product, '--map', mapping,
                    *common], 0 if admitted else 2)
                if admitted:
                    require(product.is_file() and mapping.is_file(), 'missing admitted product')
                    run(case['id']+'-'+strategy+'-Core', [CORE/'.lake/build/bin/vive', 'check', product])
                    report['core_admissions'] += 1
                    products.append(dict(strategy=strategy, core=product.read_text(), mapping=json.loads(mapping.read_text())))
                else:
                    diagnostic = json.loads(reply)['diagnostic']
                    require(diagnostic['code'] == answer['diagnostic']['code'], 'check/emission refusal disagree')
                    require(not product.exists() and not mapping.exists(), 'refused emission published products')
            record = dict(id=case['id'], case_id=original_case['id'], unused_provider=unused_provider,
                          expected=expected, check=answer, api=api, products=products)
            if unused_provider:
                require(api == current[original_case['id']]['api'], 'unused provider changed Source API')
            if args.phase == 'candidate' and case.get('preserve_api_from_baseline'):
                require(case['id'] in baseline and api == baseline[case['id']]['api'], 'old API/fingerprint changed')
            if args.phase == 'candidate' and case.get('preserve_emission_from_baseline'):
                require(case['id'] in baseline and products == baseline[case['id']]['products'], 'old Core emission/map changed')
            if (case['candidate']['status'] == 'checked' and
                    case.get('expected_check_profile', case.get('expected_profile')) == 'scalar-0-readonly-words'):
                sys.path.insert(0, str(ROOT))
                from surface.compiler.core_calls import CoreLibrary
                from surface.compiler.frontend import Diagnostic
                from surface.compiler.modules import load
                from surface.compiler.profiles import SourceProfile
                library = None
                if provider:
                    interface = json.loads(run(case['id']+'-raw-query', [CORE/'.lake/build/bin/declarations', provider]))
                    library = CoreLibrary(provider, interface, directory, experimental_word_outcomes=True,
                                          experimental_byte_views=True)
                try:
                    load(source, library, source_profile=SourceProfile.CONTROL)
                except Diagnostic as error:
                    if args.phase == 'candidate':
                        require(case['id'] in baseline_raw and error.code == baseline_raw[case['id']]['code'],
                                'raw/internal Words refusal changed from baseline')
                    report['raw_controls'].append(dict(id=case['id'], code=error.code))
                else:
                    raise RuntimeError('raw/internal byte controls gained Words authority')
            current[case['id']] = record
            report['cases'].append(record)
            unchanged(); save()
        report['status'] = 'passed-'+args.phase+'-admission-only'; save()
        print('PASS:', len(report['cases']), args.phase, 'Source cases;', report['core_admissions'], 'Core admissions;no runtime execution')
    except Exception as error:
        report.update(status='failed', error=str(error)); save(); print('FAIL:', error, file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
