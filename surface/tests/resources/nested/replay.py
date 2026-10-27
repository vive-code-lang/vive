#!/usr/bin/env python3
"""Frozen two-owner outcomes, independent file events and admitted identity fault."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from model import source as model_source

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
LIBRARY = HERE / 'library.vive'


def provider_arguments(case):
    controls = []
    for name in ('open_outer', 'open_inner', 'read', 'close_outer', 'close_inner'):
        outcome = case['provider'][name]
        controls.extend([int('err' in outcome), next(iter(outcome.values())) or 0])
    return [*case['inputs'], *controls, *case['provider']['bytes']]


def expected_reference(case):
    expected = case['expected']
    return dict(inputs=case['inputs'], ok=expected['status'] == 'returned',
                words=expected['words'], fault=None)


def wrong_owner(text):
    """Redirect reads to the other live same-nominal owner, not its type."""
    inner = re.search(r'\bcall open_inner (\w+) ', text)
    read = re.search(r'\bcall read (\w+) ', text)
    assert inner and read and inner[1] != read[1], 'expected two distinct owner slots'
    return re.sub(r'\bcall read \w+ ', 'call read ' + inner[1] + ' ', text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--joins', action='store_true', help='later six-case branch-join holdouts')
    parser.add_argument('--require-clean-source', action='store_true')
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = shutil.which(args.cc)
    env = {**os.environ, 'PATH': str(lake.parent) + os.pathsep + os.environ['PATH']}
    cases = json.loads((HERE / ('join-cases.json' if args.joins else 'cases.json')).read_text())['cases']
    source_path = HERE / ('joins.vive' if args.joins else 'program.vive')
    refusals = json.loads((HERE / 'rejections.json').read_text())['cases']
    report = dict(status='running', passed=False, freeze_commit='c546abb',
                  core_tools_built_from=args.core_tools_built_from,
                  generated_from_surface=True, reference=[], native={},
                  rejections=[], grants=[], controls=[])
    if args.joins:
        report.update(freeze_commit='e085eac', source_variant='later-branch-join-holdouts')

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

    def emit(label, strategy, library=LIBRARY, directory=out):
        path = directory / (label + '.vive')
        run(label + '-surface', [ROOT / 'surface/vive', 'emit-core-export',
            source_path, '--core-library', library, '--lake', lake,
            '--entry', 'run', '--calls', strategy, '--output', path])
        run(label + '-check', [CORE / '.lake/build/bin/vive', 'check', path])
        return path

    def native(label, path, flags):
        c = out / (label + '.c')
        binary = out / (label + '.bin')
        c.write_text(run(label + '-export', [CORE / '.lake/build/bin/nativeC',
            'export', path, 'surface_export', 'vive_nested',
            '--trust-foreign-module', LIBRARY]).stdout)
        run(label + '-cc', [cc, '-std=c11', *flags, '-I', CORE / 'runtime',
                           c, HERE / 'observer.c', '-o', binary])
        return binary

    def reference(label, path, case):
        return json.loads(run(label, [lake, 'env', 'lean', '--run',
            ROOT / 'surface/tests/results/Reference.lean', path, 'surface_export',
            ','.join(map(str, case['inputs']))]).stdout)

    def source_state():
        def git(*arguments):
            return subprocess.check_output(['git', *arguments], cwd=ROOT, text=True).strip()
        clean = subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=ROOT).returncode
        assert clean in (0, 1), 'cannot inspect tracked source state'
        return dict(commit=git('rev-parse', 'HEAD'), tree=git('rev-parse', 'HEAD^{tree}'),
                    tracked_clean=clean == 0)

    save()
    try:
        report['source_state_start'] = source_state()
        report['require_clean_source'] = args.require_clean_source
        if args.require_clean_source:
            assert report['source_state_start']['tracked_clean'], 'requires committed source'
        report.update(git_base=report['source_state_start']['commit'],
                      compiler=run('cc', [cc, '--version']).stdout.splitlines()[0])
        for case in refusals:
            path = out / (case['id'] + '.surface.vive')
            path.write_text(case['source'])
            diagnostic = json.loads(run(case['id'], [ROOT / 'surface/vive', 'check', path,
                '--core-library', LIBRARY, '--lake', lake], 2).stderr)['diagnostic']
            assert diagnostic['code'] == case['diagnostic'], (case['id'], diagnostic)
            if case['id'] == 'outer-before-inner':
                assert 'innermost' in diagnostic['message']
            report['rejections'].append(dict(id=case['id'], diagnostic=diagnostic))
        for strategy in ('inline', 'shared'):
            path = emit(strategy, strategy)
            for grant in (None, HERE / 'program.vive'):
                label = strategy + ('-ungranted' if grant is None else '-wrong-grant')
                command = [CORE / '.lake/build/bin/nativeC', 'export', path,
                           'surface_export', 'vive_nested']
                if grant:
                    command += ['--trust-foreign-module', grant]
                denied = run(label, command, 1)
                assert not denied.stdout and 'requires host trust' in denied.stderr
                report['grants'].append(dict(id=label, stdout_empty=True))
            for case in cases:
                label = strategy + '-' + case['id']
                directory = out / label
                directory.mkdir()
                library = directory / 'library.vive'
                library.write_text(model_source(case['provider']))
                generated = emit(label, strategy, library, directory)
                observed = reference(label + '-ref', generated, case)
                wanted = expected_reference(case)
                assert observed == wanted, (case['id'], observed, wanted)
                report['reference'].append(dict(strategy=strategy, id=case['id'], observed=observed))
                save()
            for profile, flags in {'O0': ['-O0'], 'O2': ['-O2'],
                    'sanitized': ['-O1', '-g', '-fsanitize=address,undefined',
                                  '-fno-omit-frame-pointer']}.items():
                label = strategy + '-' + profile
                binary = native(label, path, flags)
                observations = []
                for case in cases:
                    observed = json.loads(run(label + '-' + case['id'],
                                              [binary, *provider_arguments(case)]).stdout)
                    assert observed == case['expected'], (case['id'], observed, case['expected'])
                    observations.append(dict(id=case['id'], observed=observed))
                report['native'][label] = observations
                save()
        # Both owners have exactly the same nominal type. Core should admit
        # this wrong identity; independent result/event oracles must catch it.
        case = next(c for c in cases if c['id'] == 'ordinary-0-distinct')
        mutant = out / 'wrong-owner.vive'
        mutant.write_text(wrong_owner((out / 'inline.vive').read_text()))
        run('wrong-owner-check', [CORE / '.lake/build/bin/vive', 'check', mutant])
        binary = native('wrong-owner', mutant, ['-O2'])
        observed = json.loads(run('wrong-owner-observe', [binary, *provider_arguments(case)]).stdout)
        assert observed != case['expected'] and observed['words'] == [0, 9, 0, 0], observed
        assert observed['events'][2] == 'read:inner:ok:9', observed
        assert observed['finalizations'] == [1, 1] and observed['live'] == [False, False]
        model_path = out / ('inline-' + case['id']) / ('inline-' + case['id'] + '.vive')
        # Keep the model's relative import beside its provider.
        model_mutant = model_path.parent / 'wrong-owner-model.vive'
        model_mutant.write_text(wrong_owner(model_path.read_text()))
        run('wrong-owner-model-check', [CORE / '.lake/build/bin/vive', 'check', model_mutant])
        modeled = reference('wrong-owner-model-ref', model_mutant, case)
        assert modeled != expected_reference(case) and modeled['words'] == [0, 9, 0, 0], modeled
        report['controls'].append(dict(id='read-other-live-owner', admitted=True,
            detected=True, native=observed, reference=modeled))
        report['source_state_end'] = source_state()
        if args.require_clean_source:
            assert report['source_state_start'] == report['source_state_end'], 'source changed during replay'
        report.update(status='passed', passed=True, case_count=len(cases), limitations=[
            'Two synchronous unanchored owners, strict LIFO consumption; no general close order.',
            'Modeled Surface traps only; arbitrary Core/native/provider faults and cancellation excluded.',
            'Model checks values/custody; native temporary files independently check identity and events.',
            'Injected close refusal follows successful fclose; actual OS failure aborts the observer.',
            'No proof of native refinement, production resource coverage or token-efficiency gain.'])
        save()
        print(f'PASS: {len(cases)*2} reference / {len(cases)*6} native observations; '
              f'{len(refusals)} source refusals, four trust refusals and admitted identity control')
        return 0
    except Exception as error:
        report.update(status='failed', error=str(error))
        save()
        print('FAIL:', error)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
