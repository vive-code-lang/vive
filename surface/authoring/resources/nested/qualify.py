#!/usr/bin/env python3
"""Qualify handwritten Core against the unchanged independent resource oracle."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
FIXTURE = ROOT / 'surface/tests/resources/nested'
sys.path.insert(0, str(FIXTURE))
from replay import expected_reference, provider_arguments, wrong_owner
from model import source as model_source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--compact', action='store_true', help='later independently reviewed Core reduction')
    parser.add_argument('--helper', action='store_true', help='later independently reviewed checked-close helper')
    args = parser.parse_args()
    if args.compact and args.helper:
        parser.error('select one Core control')
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = shutil.which(args.cc)
    env = {**os.environ, 'PATH': str(lake.parent) + os.pathsep + os.environ['PATH']}
    library = FIXTURE / 'library.vive'
    source = HERE / ('core-helper.vive' if args.helper else 'core-compact.vive' if args.compact else 'core.vive')
    cases = json.loads((FIXTURE / 'cases.json').read_text())['cases']
    report = dict(status='running', passed=False, generated_from_surface=False,
                  freeze_commit='ca4136fa', core_tools_built_from=args.core_tools_built_from,
                  reference=[], native={}, grants=[], controls=[])
    if args.compact or args.helper:
        freeze = subprocess.check_output(['git','log','-1','--format=%H','--',
            str(source.relative_to(ROOT))],cwd=ROOT,text=True).strip()
        report.update(freeze_commit=freeze, source_variant='reviewed-helper-core' if args.helper else 'reviewed-compact-core')

    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        temporary = args.report.with_suffix('.tmp')
        temporary.write_text(json.dumps(report, indent=2) + '\n')
        temporary.replace(args.report)

    def run(label, argv, code=0):
        process = subprocess.run(list(map(str, argv)), cwd=CORE, env=env,
                                 text=True, capture_output=True, timeout=180)
        (out / (label + '.stdout')).write_text(process.stdout)
        (out / (label + '.stderr')).write_text(process.stderr)
        if process.returncode != code:
            raise RuntimeError(f'{label}: exit {process.returncode}: {process.stderr[-1800:]}')
        return process

    def state():
        def git(*args):
            return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()
        clean = subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=ROOT).returncode
        assert clean == 0, 'requires committed tracked source'
        return dict(commit=git('rev-parse', 'HEAD'), tree=git('rev-parse', 'HEAD^{tree}'), tracked_clean=True)

    def model_client(directory, case, mutate=False):
        directory.mkdir()
        (directory / 'library.vive').write_text(model_source(case['provider']))
        text = source.read_text().replace('../../../tests/resources/nested/library.vive', 'library.vive')
        assert text != source.read_text(), 'expected one explicit provider import'
        path = directory / 'client.vive'
        path.write_text(wrong_owner(text) if mutate else text)
        return path

    def reference(label, path, case):
        return json.loads(run(label, [lake, 'env', 'lean', '--run',
            ROOT / 'surface/tests/results/Reference.lean', path, 'run',
            ','.join(map(str, case['inputs']))]).stdout)

    def native(label, path, flags):
        c = out / (label + '.c')
        binary = out / (label + '.bin')
        c.write_text(run(label + '-export', [CORE / '.lake/build/bin/nativeC',
            'export', path, 'run', 'vive_nested', '--trust-foreign-module', library]).stdout)
        run(label + '-cc', [cc, '-std=c11', *flags, '-I', CORE / 'runtime',
                           c, FIXTURE / 'observer.c', '-o', binary])
        return binary

    save()
    try:
        report['source_state_start'] = state()
        report.update(git_base=report['source_state_start']['commit'],
                      compiler=run('cc', [cc, '--version']).stdout.splitlines()[0])
        run('client-check', [CORE / '.lake/build/bin/vive', 'check', source])
        for label, grant in [('ungranted', None), ('wrong-grant', source)]:
            command = [CORE / '.lake/build/bin/nativeC', 'export', source, 'run', 'vive_nested']
            if grant:
                command += ['--trust-foreign-module', grant]
            refused = run(label, command, 1)
            assert not refused.stdout and 'requires host trust' in refused.stderr
            report['grants'].append(dict(id=label, stdout_empty=True))
        for case in cases:
            path = model_client(out / case['id'], case)
            observed = reference(case['id'] + '-ref', path, case)
            assert observed == expected_reference(case), (case['id'], observed, expected_reference(case))
            report['reference'].append(dict(id=case['id'], observed=observed))
            save()
        for profile, flags in {'O0': ['-O0'], 'O2': ['-O2'],
                'sanitized': ['-O1', '-g', '-fsanitize=address,undefined',
                              '-fno-omit-frame-pointer']}.items():
            binary = native(profile, source, flags)
            observations = []
            for case in cases:
                observed = json.loads(run(profile + '-' + case['id'],
                    [binary, *provider_arguments(case)]).stdout)
                assert observed == case['expected'], (case['id'], observed, case['expected'])
                observations.append(dict(id=case['id'], observed=observed))
            report['native'][profile] = observations
            save()
        case = next(c for c in cases if c['id'] == 'ordinary-0-distinct')
        mutant = out / 'wrong-owner.vive'
        mutant.write_text(wrong_owner(source.read_text()).replace(
            '../../../tests/resources/nested/library.vive', os.path.relpath(library, out)))
        run('wrong-owner-check', [CORE / '.lake/build/bin/vive', 'check', mutant])
        binary = native('wrong-owner', mutant, ['-O2'])
        observed = json.loads(run('wrong-owner-observe', [binary, *provider_arguments(case)]).stdout)
        assert observed != case['expected'] and observed['words'] == [0, 9, 0, 0], observed
        assert observed['events'][2] == 'read:inner:ok:9'
        assert observed['finalizations'] == [1, 1] and observed['live'] == [False, False]
        path = model_client(out / 'wrong-owner-model', case, mutate=True)
        run('wrong-owner-model-check', [CORE / '.lake/build/bin/vive', 'check', path])
        modeled = reference('wrong-owner-model-ref', path, case)
        assert modeled != expected_reference(case) and modeled['words'] == [0, 9, 0, 0]
        report['controls'].append(dict(id='read-other-live-owner', admitted=True, detected=True,
                                      native=observed, reference=modeled))
        report['source_state_end'] = state()
        assert report['source_state_start'] == report['source_state_end'], 'source changed during replay'
        report.update(status='passed', passed=True, case_count=len(cases), limitations=[
            'Finite visible development cases; not held-out authoring or universal equivalence.',
            'Modeled traps only; no arbitrary Core/native/provider fault or cancellation guarantee.',
            'Close refusal is injected after successful fclose; actual OS failure aborts the observer.',
            'The handwritten client merges equivalent branches and omits a statically false loop.',
            'No token ratio, whole-agent cost, native refinement or deployment-size claim.'])
        save()
        print(f'PASS: {len(cases)} reference / {len(cases)*3} native; two trust refusals and admitted wrong-owner control')
        return 0
    except Exception as error:
        report.update(status='failed', error=str(error))
        save()
        print('FAIL:', error)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
