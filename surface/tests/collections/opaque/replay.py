#!/usr/bin/env python3
"""Qualify shared owners and public edit traps against the original vector oracle."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
VECTOR = HERE.parent/'vector'
ORACLE = json.loads((VECTOR/'cases.json').read_text())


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
    if not cc:
        raise RuntimeError('A real native compiler is required')
    env = {**os.environ, 'PATH': str(lake.parent)+os.pathsep+os.environ['PATH']}
    report = dict(status='running', oracle_freeze='61e26a79',
                  core_tools_built_from=args.core_tools_built_from,
                  reference={}, native={}, controls=[], commands=[])

    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        temporary = args.report.with_suffix('.tmp')
        temporary.write_text(json.dumps(report, indent=2)+'\n'); temporary.replace(args.report)

    def state():
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=ROOT,
                       capture_output=True, check=True)
        return {key: subprocess.check_output(['git', 'rev-parse', ref], cwd=ROOT, text=True).strip()
                for key, ref in [('commit', 'HEAD'), ('tree', 'HEAD^{tree}')]}

    def run(label, argv, *, stdin=None, artifact=False):
        result = subprocess.run(list(map(str, argv)), cwd=CORE, env=env, input=stdin,
                                text=True, capture_output=True, timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout)
        (out/(label+'.stderr')).write_text(result.stderr)
        command = dict(label=label, argv=list(map(str, argv)), exit_code=result.returncode,
                       stdout_bytes=len(result.stdout.encode()), stderr=result.stderr)
        command['stdout_artifact' if artifact else 'stdout'] = (
            'Generated C remains outside retained evidence' if artifact else result.stdout)
        report['commands'].append(command); save()
        if result.returncode:
            raise RuntimeError(label+': '+result.stderr[-1500:])
        return result.stdout

    def reference(label, source, cases):
        operands = [','.join(map(str, c['inputs']))+'/'+str(c.get('deny_allocation', -1)) for c in cases]
        return [json.loads(line) for line in run(label, [lake, 'env', 'lean', '--run',
                VECTOR/'Reference.lean', source, *operands]).splitlines()]

    def native(label, source, cases, flags):
        folder = out/label; folder.mkdir()
        (folder/'unit.c').write_text(run(label+'-export', [CORE/'.lake/build/bin/nativeC',
            'export', source, 'surface_export', 'vive_vector'], artifact=True))
        shutil.copyfile(VECTOR/'observer.c', folder/'observer.c')
        binary = folder/'observe'
        run(label+'-cc', [cc, '-std=c11', *flags, '-I', CORE/'runtime', folder/'observer.c', '-o', binary])
        tape = ''.join(' '.join(map(str, c['inputs']+[c.get('deny_allocation', -1)]))+'\n' for c in cases)
        result = [json.loads(line) for line in run(label, [binary], stdin=tape).splitlines()]
        if '-fsanitize=address,undefined' in flags:
            assert report['commands'][-1]['stderr'] == '', 'Sanitizer execution diagnostics'
        return result

    def check_reference(rows, cases):
        assert len(rows) == len(cases)
        for row, case in zip(rows, cases):
            expected = case['expected']
            assert row['status'] == ('trap' if expected['status']=='trapped' else expected['status'])
            assert row['words'] == expected['words']
            assert row['allocation_attempts'] == expected['allocation_attempts']
            assert row['elements_held'] == 0 and row['fault'] is None

    save()
    try:
        report['source_state_start'] = state()
        run('core-source-identity', ['git', 'diff', '--exit-code', args.core_tools_built_from, '--', '.'])
        report['compiler'] = run('cc-version', [cc, '--version']).splitlines()[0]
        cases = ORACLE['cases']
        for kind, source in [('library', HERE/'application.vive'), ('guarded', HERE/'guarded/application.vive')]:
            for strategy in ('inline', 'shared'):
                label = kind+'-'+strategy; lowered = out/(label+'.vive')
                run(label+'-emit', [ROOT/'surface/vive', 'emit-core-export', source, '--entry', 'run',
                    '--calls', strategy, '--core-library', CORE/'std/owned_vector.vive',
                    '--lake', lake, '--core-query', 'compiled', '--output', lowered])
                run(label+'-admit', [CORE/'.lake/build/bin/vive', 'check', lowered])
                rows = reference(label+'-reference', lowered, cases); check_reference(rows, cases)
                report['reference'][label] = rows; save()
                profiles = dict(O0=['-O0'], O2=['-O2'], sanitized=[
                    '-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer'])
                for profile, flags in profiles.items():
                    rows = native(label+'-'+profile, lowered, cases, flags)
                    assert len(rows) == len(cases)
                    assert rows == [c['expected'] for c in cases]
                    report['native'][label+'-'+profile] = rows; save()
                for mutation, case_id in ORACLE['controls'].items():
                    text = lowered.read_text()
                    operation = 'pop' if mutation=='wrong-pop' else 'push'
                    calls = list(re.finditer(r'call vector_'+operation+r'<word> (\w+) (\w+) -> (\w+) (\w+)', text))
                    assert len(calls) == 1
                    owner, item, ok, err = calls[0].groups(); branch = ok if operation=='pop' else err
                    instruction = ('  set '+item+' 0\n' if operation=='pop' else
                        '  call vector_clear<word> '+owner+' -> mutation_done mutation_done\nmutation_done:\n')
                    assert text.count(branch+':\n') == 1
                    name = label+'-'+mutation; changed = out/(name+'.vive')
                    changed.write_text(text.replace(branch+':\n', branch+':\n'+instruction))
                    run(name+'-admit', [CORE/'.lake/build/bin/vive', 'check', changed])
                    case = next(c for c in cases if c['id']==case_id)
                    ref = reference(name+'-reference', changed, [case])[0]
                    observed = native(name+'-native', changed, [case], ['-O2'])[0]
                    wrong = [0,0,0,1] if operation=='pop' else [2,0,0,0]
                    assert observed == case['expected'] | dict(words=wrong)
                    assert ref['words'] == wrong != case['expected']['words']
                    assert ref['status'] == 'returned' and ref['elements_held'] == 0 and ref['fault'] is None
                    assert ref['allocation_attempts'] == case['expected']['allocation_attempts']
                    report['controls'].append(dict(id=name, admitted=True, detected=True, reference=ref, native=observed)); save()
                print(label, 'passed 32 Reference / 96 native and two admitted controls', flush=True)
        report['source_state_end'] = state()
        assert report['source_state_start'] == report['source_state_end']
        report.update(status='passed', reference_count=128, native_count=384,
            limits=['Finite synchronous word-resource module qualification only.',
                    'No native refinement proof, async finalizer, host resource transport or efficiency claim.'])
    except Exception as error:
        report.update(status='failed', error=str(error)); raise
    finally:
        save()


if __name__ == '__main__':
    main()
