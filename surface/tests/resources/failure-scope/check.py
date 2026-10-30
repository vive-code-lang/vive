#!/usr/bin/env python3
"""Qualify isolated failure scopes against frozen native and Reference histories."""
import argparse
from collections import defaultdict
from copy import deepcopy
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
BASE = HERE.parent / 'stored-choice/lossless'
sys.path.insert(0, str(ROOT))
native = importlib.import_module('surface.tests.resources.stored-choice.lossless.check')
reference = importlib.import_module('surface.tests.resources.stored-choice.lossless.reference_check')
BAD = 'second-finalizer-error-5'
SCOPE = ('Finite isolated syntax experiment, not public admission. Native observes physical '
         'allocations/descriptors and events; Reference uses checked scripted leaves, actual '
         'frames and allocation attempts. No general provider/native equivalence proof, '
         'async settlement, native-fault recovery or whole-agent token gate.')
ADMISSION_SCOPE = ('Three additional frozen source neighbors, with actual native and scripted '
    'Reference execution against unchanged literal policy histories and manual Core controls. '
    'Normal syntax remains closed; no imported-marker, native-refinement or whole-agent claim.')


def corpus():
    original = json.loads((BASE / 'cases.json').read_text())['cases']
    indexed = {case['id']: case for case in original}
    keep = []
    for row in json.loads((HERE / 'keep-cases.json').read_text())['cases']:
        case = deepcopy(indexed[row['baseline_id']])
        case['expected'].update(kind=row['kind'], payload=row['payload'])
        keep.append(case)
    malformed = json.loads((HERE / 'finalizer-error-cases.json').read_text())['cases']
    policies = {policy: deepcopy(original if policy == 'replace' else keep) +
                [deepcopy(case) for case in malformed if case['policy'] == policy]
                for policy in ('replace', 'keep')}
    forms = {}
    template = (HERE / 'client.vive.in').read_text()
    neighbors = json.loads((HERE / 'source-neighbors.json').read_text())['cases']
    for row in neighbors:
        source = template
        for old, new in row['edits']:
            assert old in source
            source = source.replace(old, new)
        policy = 'keep' if 'using keep' in source else 'replace'
        forms[row['id']] = dict(source=source, policy=policy, admission=row['experimental'])
    assert len(forms) == 16 and sum(f['admission'] == 'admit' for f in forms.values()) == 5
    return policies, forms


def admission_corpus():
    policies, bases = corpus()
    forms = {}
    for row in json.loads((HERE / 'admission-cases.json').read_text())['cases']:
        source = bases[row['base']]['source']
        for old, new in row['edits']:
            assert old in source
            source = source.replace(old, new)
        forms[row['id']] = dict(source=source, policy=bases[row['base']]['policy'],
                               admission=row['isolated'], diagnostic=row.get('code'))
    assert len(forms) == 6 and sum(f['admission'] == 'admit' for f in forms.values()) == 3
    return policies, forms


def profile_contract(name):
    if name == 'original':
        return dict(scope=SCOPE, native=945, reference=315, admitted=5, normal=16, refused=11,
                    retained_client='explicit-replacement')
    assert name == 'admission-neighbors'
    return dict(scope=ADMISSION_SCOPE, native=651, reference=217, admitted=3, normal=6, refused=3,
                retained_client='contextual-policy-identifiers')


def bad_finalizer(text):
    old = 'refused:\n  set code failure\n  return err\nend'
    assert text.count(old) == 1
    return text.replace(old, 'refused:\n  eq failure 4 -> malformed ordinary\n'
        'malformed:\n  set code 5\n  return err\nordinary:\n  set code failure\n  return err\nend')


def moved_imports(text, origin, destination):
    lines = text.splitlines()
    for i, line in enumerate(lines):
        if line.startswith('import ') and line.endswith('.vive'):
            target = (origin / line.removeprefix('import ')).resolve()
            lines[i] = 'import ' + os.path.relpath(target, destination)
    return '\n'.join(lines) + '\n'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts', type=Path, required=True)
    p.add_argument('--lake', type=Path, required=True)
    p.add_argument('--core-tools-built-from', required=True)
    p.add_argument('--source-suite', choices=('original','admission-neighbors'), default='original')
    p.add_argument('--normal', action='store_true', help='exercise ordinary CLI admission and emission')
    p.add_argument('--temporary-outputs', action='store_true', help='opt-in Python emitter; requires --normal source admission')
    p.add_argument('--lazy-locals', action='store_true', help='separate scalar-local experiment; implies --temporary-outputs')
    p.add_argument('--omit-scratch-drops', action='store_true')
    args = p.parse_args()
    if args.omit_scratch_drops:
        assert not args.lazy_locals, 'separate experiments'
        args.temporary_outputs = True
    if args.lazy_locals:
        args.temporary_outputs = True
    if args.temporary_outputs and not args.normal:
        p.error('--temporary-outputs requires --normal')
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    built = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert revision == built
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--', 'core',
        'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT)),
        str(BASE.relative_to(ROOT))], cwd=ROOT, text=True).strip()
    contract = profile_contract(args.source_suite)
    policies, forms = corpus() if args.source_suite == 'original' else admission_corpus()
    report = dict(status='running', source_revision=revision, core_tools_built_from=built,
        working_changes=[], commands=[], runs=[], source_checks=[], native_observations=0,
        reference_observations=0, public_admission=args.normal, scope=('Normal CLI qualification against frozen policy histories; finite evidence only.' if args.normal else contract['scope']),
        source_files=[str(path.relative_to(ROOT)) for path in sorted(HERE.iterdir()) if path.is_file()],
        oracle_freezes=dict(original='5372a473', keep='cdf7bb2c', malformed='ca73fe1b'))
    if args.normal:
        report['qualification_route'] = 'terminal-scalar-v1' if args.omit_scratch_drops else 'lazy-scalar-v1' if args.lazy_locals else 'temporary-words-v1' if args.temporary_outputs else 'normal-cli-v1'
    if args.temporary_outputs:
        report['experimental_emission'] = True
        report['lazy_locals'] = args.lazy_locals
        report['omit_scratch_drops'] = args.omit_scratch_drops
        report['scope'] = 'Experimental temporary-word emitter with normal source admission; unchanged independent resource histories; no default-emitter or deployment claim.'
    if args.source_suite != 'original':
        report['source_suite'] = args.source_suite

    def norm(text):
        return text.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def run(label, argv, stdin=None, cwd=ROOT, expected_exit=0, emission=False, diagnostic_stderr=False):
        try:
            process = subprocess.run([str(a) for a in argv], cwd=cwd, input=stdin,
                capture_output=True, text=True, timeout=180,
                env={**os.environ, 'ASAN_OPTIONS':'detect_leaks=1', 'UBSAN_OPTIONS':'halt_on_error=1'})
        except subprocess.TimeoutExpired:
            report['commands'].append(dict(label=label, argv=[norm(str(a)) for a in argv],
                outcome='timeout', timeout_seconds=180))
            save()
            raise
        row = dict(label=label, argv=[norm(str(a)) for a in argv], cwd=norm(str(cwd)),
            exit_code=process.returncode, stderr=norm(process.stderr))
        row.update({'stdout_bytes':len(process.stdout.encode())} if emission else {'stdout':norm(process.stdout)})
        if stdin is not None:
            row['stdin'] = stdin
        report['commands'].append(row)
        save()
        assert process.returncode == expected_exit, (label, process.stdout, process.stderr)
        if diagnostic_stderr:
            assert not process.stdout and process.stderr, (label, process.stdout, process.stderr)
            return process.stderr
        assert not process.stderr, (label, process.stdout, process.stderr)
        return process.stdout

    def declarations(provider):
        data = run(str(provider.relative_to(out)) + '-declarations',
                   [CORE / '.lake/build/bin/declarations', provider])
        path = provider.with_suffix('.json')
        path.write_text(data)
        assert 'procedures' in json.loads(data)
        return path

    def emit(label, client, provider, interface, destination, strategy):
        if args.temporary_outputs:
            value = json.loads(run(label + '-emit', [sys.executable, HERE.parents[1] / 'temporary-words/emit.py',
                client, '--entry', 'run', '--provider', provider, '--interface', interface,
                '--calls', strategy, '--output', destination,
                *(['--lazy-locals'] if args.lazy_locals else ['--omit-scratch-drops'] if args.omit_scratch_drops else [])]))
            assert value['status'] == 'experimental-emission' and value['temporary_outputs']
            assert value.get('lazy_locals', False) == args.lazy_locals
            assert value.get('omit_scratch_drops', False) == args.omit_scratch_drops
            assert destination.read_text()
            return
        if args.normal:
            run(label + '-emit', [ROOT / 'surface/vive', 'emit-core-export', client,
                '--entry', 'run', '--core-library', provider, '--core-query', 'compiled',
                '--lake', lake, '--calls', strategy, '--output', destination])
            assert destination.read_text()
            return
        receipt = json.loads(run(label + '-emit', [sys.executable, HERE / 'emit.py', client,
            '--provider', provider, '--interface', interface, '--output', destination, '--calls', strategy]))
        assert receipt['status'] == 'checked-experimental'
        assert receipt['report']['ordinary_custody_rechecked'] and not receipt['report']['public_admission']
        assert json.loads(destination.with_suffix('.map.json').read_text())['mappings']

    def manual(policy, directory, provider):
        source = BASE / 'control.vive' if policy == 'replace' else HERE / 'control-keep.vive'
        destination = directory / 'control.vive'
        destination.write_text(source.read_text().replace('import provider.vive',
                              'import ' + os.path.relpath(provider, directory)))
        return destination

    def check_core(label, source):
        run(label + '-core-check', [CORE / '.lake/build/bin/vive', 'check', source])

    try:
        run('clang-version', ['clang-18', '--version'])
        run('lean-version', [lake, 'env', 'lean', '--version'], cwd=CORE)
        providers = {}
        for variant in ('original', BAD):
            directory = out / 'native-providers' / variant
            directory.mkdir(parents=True)
            text = moved_imports((BASE / 'provider.vive').read_text(), BASE, directory)
            provider = directory / 'provider.vive'
            provider.write_text(bad_finalizer(text) if variant == BAD else text)
            check_core(variant, provider)
            providers[variant] = (provider, declarations(provider))
        provider, interface = providers['original']
        clients = out / 'clients'
        clients.mkdir()
        for name, form in forms.items():
            client = clients / (name + '.vive')
            client.write_text(form['source'])
            if args.normal:
                accepted = form['admission'] == 'admit'
                value = run(name + '-normal-check', [ROOT / 'surface/vive', 'check', client,
                    '--core-library', provider, '--core-query', 'compiled', '--lake', lake],
                    expected_exit=0 if accepted else 2, diagnostic_stderr=not accepted)
                normal = json.loads(value)
                diagnostic = normal
            else:
                refused = json.loads(run(name + '-normal-refusal', [ROOT / 'surface/vive', 'check', client,
                    '--core-library', provider, '--core-query', 'compiled', '--lake', lake],
                    expected_exit=2, diagnostic_stderr=True))
                diagnostic = refused['diagnostic']
                assert diagnostic['code'] == 'S_UNSUPPORTED'
                assert diagnostic['message'] == 'statement is outside scalar-0'
            probe = json.loads(run(name + '-isolated-check', [sys.executable, HERE / 'emit.py', client,
                '--provider', provider, '--interface', interface],
                expected_exit=0 if form['admission'] == 'admit' else 2))
            assert probe['status'] == ('checked-experimental' if form['admission'] == 'admit' else 'rejected')
            if args.normal and form['admission'] != 'admit':
                expected = 'S_IMPORT' if name == 'unresolved-import' else probe['diagnostic']['code']
                assert normal['diagnostic']['code'] == expected
            if form.get('diagnostic'):
                assert probe['diagnostic']['code'] == form['diagnostic']
            report['source_checks'].append(dict(id=name, normal=diagnostic, isolated=probe))
        retained = out / 'retained'
        retained.mkdir()
        retained_provider = retained / 'provider.vive'
        retained_provider.write_text((HERE / 'retained-provider.vive').read_text())
        check_core('retained-owner', retained_provider)
        retained_interface = declarations(retained_provider)
        refused = json.loads(run('retained-owner-isolated-refusal', [sys.executable, HERE / 'emit.py',
            clients / (contract['retained_client'] + '.vive'), '--provider', retained_provider,
            '--interface', retained_interface], expected_exit=2))
        assert refused['diagnostic']['code'] == 'S_LIBRARY' and 'occupancy' in refused['diagnostic']['message']
        report['retained_owner_refusal'] = refused

        admitted = {name: form for name, form in forms.items() if form['admission'] == 'admit'}
        subjects = [(name, form['policy'], strategy) for name, form in admitted.items()
                    for strategy in ('inline', 'shared')]
        subjects += [('manual-' + policy, policy, 'core') for policy in policies]
        for name, policy, strategy in subjects:
            groups = defaultdict(list)
            for case in policies[policy]:
                variant = BAD if case.get('provider_variant') == BAD else 'original'
                groups[variant].append(case)
            for variant, cases in groups.items():
                label = name + '-' + strategy + '-' + variant
                directory = out / 'native' / label
                directory.mkdir(parents=True)
                provider, interface = providers[variant]
                source, entry = directory / 'emitted.vive', 'surface_export'
                if strategy == 'core':
                    source, entry = manual(policy, directory, provider), 'observe'
                else:
                    emit(label, clients / (name + '.vive'), provider, interface, source, strategy)
                check_core(label, source)
                c = run(label + '-export', [CORE / '.lake/build/bin/nativeC', 'export', source, entry,
                    'vive_observe', '--trust-foreign-module', native.PEER / 'handles.vive',
                    '--trust-foreign-module', provider], emission=True)
                (directory / 'generated.c').write_text(c)
                inputs = ''.join(' '.join(map(str, case['input'] + [0 if variant == BAD else
                    native.VARIANTS[case.get('provider_variant', 'original')]])) + '\n' for case in cases)
                for mode, flags in native.MODES.items():
                    binary = directory / mode
                    run(label + '-' + mode + '-build', ['clang-18', '-std=c11', *flags,
                        '-I', CORE / 'runtime', '-I', native.PEER, '-I', directory,
                        BASE / 'host.c', BASE / 'provider.c', '-o', binary])
                    actual = [native.decode(line) for line in run(label + '-' + mode + '-run',
                        [binary], stdin=inputs).splitlines()]
                    assert actual == [case['expected'] for case in cases], (label, mode, actual)
                    report['runs'].append(dict(receiver='native', subject=name, strategy=strategy,
                        provider=variant, mode=mode, cases=[case['id'] for case in cases], observations=actual))
                    report['native_observations'] += len(actual)
                    save()

        for name, policy, strategy in subjects:
            groups = defaultdict(list)
            for case in policies[policy]:
                model_case = deepcopy(case)
                bad = case.get('provider_variant') == BAD
                if bad:
                    model_case['provider_variant'] = 'original'
                groups[(reference.environment(model_case), bad)].append(case)
            for (world, bad), cases in groups.items():
                key = '-'.join(map(str, world)) + ('-bad-error' if bad else '')
                label = name + '-' + strategy + '-' + key
                directory = out / 'reference' / label
                directory.mkdir(parents=True)
                text = (BASE / 'scripted.vive.in').read_text()
                substitutions = {'@CHOICE_IMPORT@':os.path.relpath(native.PEER / 'choice.vive', directory),
                    '@FAIL_OPEN@':str(world[0]), '@FAIL_FIRST_OWNER@':str(world[1]),
                    '@FAIL_SECOND_OWNER@':str(world[2]), '@BEHAVIOR@':str(world[3])}
                for old, new in substitutions.items():
                    assert old in text
                    text = text.replace(old, new)
                assert '@' not in text
                provider = directory / 'provider.vive'
                provider.write_text(bad_finalizer(text) if bad else text)
                source, entry = directory / 'emitted.vive', 'surface_export'
                if strategy == 'core':
                    source, entry = manual(policy, directory, provider), 'observe'
                else:
                    emit(label, clients / (name + '.vive'), provider, declarations(provider), source, strategy)
                check_core(label, source)
                actual = [reference.decode_reference(line) for line in run(label + '-reference',
                    [lake, 'env', 'lean', '--run', BASE / 'Trace.lean', source, entry],
                    stdin=''.join(reference.input_row(case) + '\n' for case in cases), cwd=CORE).splitlines()]
                assert actual == [reference.expected_reference(case) for case in cases], (label, actual)
                report['runs'].append(dict(receiver='reference', subject=name, strategy=strategy,
                    environment=key, cases=[case['id'] for case in cases], observations=actual))
                report['reference_observations'] += len(actual)
                save()
        assert report['native_observations'] == contract['native']
        assert report['reference_observations'] == contract['reference']
        report.update(status='passed', admitted_source_forms=contract['admitted'], normal_source_refusals=contract['refused'] if args.normal else contract['normal'],
                      isolated_source_refusals=contract['refused'], retained_owner_source_refusals=1)
        save()
        print(f"PASS: {contract['native']} native and {contract['reference']} scripted Reference observations; route={'normal CLI' if args.normal else 'isolated / normal closed'}")
    except BaseException:
        report['status'] = 'failed'
        save()
        raise


if __name__ == '__main__':
    main()
