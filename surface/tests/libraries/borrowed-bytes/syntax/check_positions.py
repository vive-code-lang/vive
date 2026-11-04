"""Record a frozen literal-position admission phase without changing the compiler."""
import argparse
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORPORA = ('literal-positions.json', 'literal-ordering.json')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--freeze', required=True)
    parser.add_argument('--diagnostic-freeze', required=True)
    parser.add_argument('--phase', choices=('baseline', 'candidate'), default='baseline')
    parser.add_argument('--adopt-helper-windows', action='store_true',
                        help='candidate only: apply the explicit later normal-helper supersession')
    args = parser.parse_args()
    if args.adopt_helper_windows and args.phase != 'candidate':
        parser.error('--adopt-helper-windows requires --phase candidate')
    out, lake = args.artifacts.resolve(), args.lake.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    revision = git('rev-parse', 'HEAD')
    build = git('rev-parse', args.core_tools_built_from)
    freeze = git('rev-parse', args.freeze)
    diagnostic_freeze = git('rev-parse', args.diagnostic_freeze)
    guarded = ['core', 'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT))]

    def unchanged():
        assert git('rev-parse', 'HEAD') == revision, 'HEAD changed during receiver'
        assert not git('status', '--porcelain', '--', *guarded), 'guarded source is dirty'

    unchanged()
    assert not git('diff', build, revision, '--', 'core'), 'Core differs from tool build'
    for name in CORPORA:
        path = HERE / name
        frozen = subprocess.check_output(
            ['git', 'show', freeze + ':' + str(path.relative_to(ROOT))], cwd=ROOT)
        assert frozen == path.read_bytes(), 'corpus changed after freeze: ' + name
    correction_path = HERE / 'position-corrections.json'
    assert subprocess.check_output(['git', 'show', diagnostic_freeze + ':' +
        str(correction_path.relative_to(ROOT))], cwd=ROOT) == correction_path.read_bytes()
    corrections = json.loads(correction_path.read_text())['corrections']
    adoption_path = HERE.parent / 'helpers/adoption.json'
    adoptions = (json.loads(adoption_path.read_text())['superseded_refusals']
                 if args.adopt_helper_windows else [])
    phase_label = 'current' if args.phase == 'baseline' else 'candidate'
    report = dict(status='running', route=f'literal-position-{phase_label}-admission-v1',
                  phase=args.phase,
                  source_revision=revision, core_tools_built_from=build,
                  contract_freeze=freeze, diagnostic_freeze=diagnostic_freeze,
                  later_helper_adoption=args.adopt_helper_windows,
                  runtime_execution=False,
                  commands=[], cases=[], core_admissions=0,
                  limits='Selected-phase public check/emission and actual Core admission only; '
                         'no Reference/native execution or normal-tool/edit/freshness qualification.')

    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        temp = out / 'report.tmp'
        temp.write_text(json.dumps(report, indent=2) + '\n')
        temp.replace(out / 'report.json')

    def run(label, argv, code=0):
        try:
            result = subprocess.run(list(map(str, argv)), cwd=ROOT, text=True,
                                    capture_output=True, timeout=120)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(label=label, argv=list(map(norm, argv)),
                outcome='timeout', stdout=norm(error.stdout or ''), stderr=norm(error.stderr or '')))
            save()
            raise
        report['commands'].append(dict(label=label, argv=list(map(norm, argv)),
            exit_code=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)))
        save()
        assert result.returncode == code, (label, result.stdout, result.stderr)
        assert not result.stderr if code == 0 else not result.stdout
        return result.stdout if code == 0 else result.stderr

    save()
    try:
        for name in CORPORA:
            corpus = json.loads((HERE / name).read_text())
            group = name.removesuffix('.json')
            directory = out / group
            directory.mkdir()
            if name == 'literal-ordering.json':
                provider = directory / 'provider.vive'
                provider.write_text(corpus['native_provider'])
                model = directory / 'reference-provider.vive'
                model.write_text(corpus['reference_provider'])
                run(group + '-model-check', [ROOT / 'core/.lake/build/bin/vive', 'check', model])
            else:
                provider = ROOT / corpus['provider']
            run(group + '-provider-check', [ROOT / 'core/.lake/build/bin/vive', 'check', provider])
            common = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake]
            for case in corpus['cases']:
                unchanged()
                folder = directory / case['id']
                folder.mkdir()
                source = folder / 'source.vive'
                source.write_text(case['source'])
                original = source.read_bytes(), source.stat().st_mode
                expected = dict(case[args.phase])
                for correction in corrections:
                    if correction['corpus'] == name and correction['case'] == case['id']:
                        assert args.phase in correction['phases']
                        assert expected == dict(status='rejected', code=correction['old_code'])
                        expected['code'] = correction['new_code']
                for adoption in adoptions:
                    if adoption['corpus'] == str((HERE/name).relative_to(ROOT)) and adoption['case'] == case['id']:
                        if expected != adoption['historical']:
                            raise RuntimeError('helper adoption does not match the frozen refusal')
                        expected = dict(adoption['normal'])
                code = 0 if expected['status'] == 'checked' else 2
                prefix = group + '-' + case['id']
                reply = json.loads(run(prefix + '-check',
                    [ROOT / 'surface/vive', 'check', source, *common], code))
                assert reply['status'] == expected['status'], (prefix, reply)
                if code:
                    assert reply['diagnostic']['code'] == expected['code'], (prefix, reply)
                else:
                    assert reply['core_admission'] == 'not-run', (prefix, reply)
                products = []
                for strategy in ('inline', 'shared'):
                    product, mapping = folder / (strategy + '.vive'), folder / (strategy + '.map.json')
                    text = run(prefix + '-' + strategy, [ROOT / 'surface/vive', 'emit-core-export',
                        source, '--entry', case.get('entry', 'run'), '--calls', strategy,
                        '--output', product, '--map', mapping, *common], code)
                    if code:
                        assert json.loads(text)['diagnostic']['code'] == expected['code']
                        assert not product.exists() and not mapping.exists()
                    else:
                        assert not text
                        run(prefix + '-' + strategy + '-Core-check',
                            [ROOT / 'core/.lake/build/bin/vive', 'check', product])
                        report['core_admissions'] += 1
                        products.append(dict(strategy=strategy, core=norm(product.read_text()),
                                             mapping=json.loads(mapping.read_text())))
                assert (source.read_bytes(), source.stat().st_mode) == original
                assert not list(folder.glob('.*.tmp'))
                report['cases'].append(dict(corpus=name, id=case['id'], source=case['source'],
                                            frozen_expected=case[args.phase], expected=expected,
                                            products=products))
                save()
        unchanged()
        report['status'] = f'passed-{phase_label}-admission-only'
    except BaseException:
        report['status'] = 'failed'
        raise
    finally:
        save()
    print(f"Passed {len(report['cases'])} {args.phase} Source cases and "
          f"{report['core_admissions']} actual Core admissions; no runtime execution.")


if __name__ == '__main__':
    main()
