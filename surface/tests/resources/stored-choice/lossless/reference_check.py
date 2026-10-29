#!/usr/bin/env python3
"""Execute the frozen histories with finite scripted leaves in Core Reference."""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT / 'core'
VARIANTS = {'original': 0, 'second-value-256': 1, 'second-refuses': 2}
SCOPE = ('Finite scripted-provider twin, not execution of the foreign OS provider. '
         'Observes actual checked Core frames, outcome, payload, acquisition/release/primary '
         'events, carrier allocation attempts and zero remaining held bytes. Physical '
         'descriptor counts and payload allocation sizes belong to the separate native run. '
         'No new syntax, general provider equivalence or native refinement proof.')


def environment(case):
    """Map input release-call bits to owners for this frozen two-owner client.

    No expected outcome/event is consulted. With two acquisitions owner 2 is
    released first, including allocation refusal after its successful open.
    When the first carrier refuses or the second open refuses, only owner 1
    reaches release. This finite mapping is not a stateful OS-provider model.
    """
    _, _, _, _, _, denied, refused_open, mask = case['input']
    only_first = denied == 0 or refused_open == 2
    first_refuses = bool(mask & (1 if only_first else 2))
    second_refuses = bool(mask & 1)
    return (refused_open, int(first_refuses), int(second_refuses),
            VARIANTS[case.get('provider_variant', 'original')])


def input_row(case):
    values = case['input']
    return ' '.join(map(str, values[:5])) + ' ' + ('none' if values[5] == -1 else str(values[5]))


def expected_reference(case):
    expected = case['expected']
    return dict(kind=expected['kind'], payload=expected['payload'],
                allocation_attempts=expected['allocation_and_io'][0], held_bytes=0,
                events=expected['events'])


def decode_reference(line):
    fields = line.split()
    assert len(fields) == 6
    returned, tag, payload, attempts, held = map(int, fields[:5])
    assert returned in (0, 1) and attempts >= 0 and held >= 0
    if returned:
        assert tag in (0, 1)
        kind = 'ok' if tag == 0 else 'err'
    else:
        assert tag == payload == 2**64 - 1, 'trap published a result'
        kind, payload = 'trap', None
    return dict(kind=kind, payload=payload, allocation_attempts=attempts,
                held_bytes=held, events=[] if fields[5] == '-' else fields[5].split(','))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    built = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert revision == built
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--',
        'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT)), 'core'], cwd=ROOT, text=True).strip()
    cases = json.loads((HERE / 'cases.json').read_text())['cases']
    groups = defaultdict(list)
    for case in cases:
        groups[environment(case)].append(case)
    report = dict(status='running', source_revision=revision, core_tools_built_from=built,
        working_changes=[], commands=[], runs=[], environments={},
        source_files=[str((HERE / name).relative_to(ROOT)) for name in
                      ('cases.json', 'scripted.vive.in', 'Trace.lean', 'client.vive', 'control.vive', 'reference_check.py')],
        route='public Surface CLI and independent manual Core control; scripted Core Reference leaves',
        reference_execution=True, native_execution=False, new_syntax_admission=False, limits=SCOPE)

    def norm(text):
        return text.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def run(label, argv, stdin=None, cwd=ROOT):
        try:
            process = subprocess.run([str(a) for a in argv], cwd=cwd, input=stdin,
                capture_output=True, text=True, timeout=180)
        except subprocess.TimeoutExpired:
            report['commands'].append(dict(label=label, argv=[norm(str(a)) for a in argv],
                                          outcome='timeout', timeout_seconds=180))
            save()
            raise
        report['commands'].append(dict(label=label, argv=[norm(str(a)) for a in argv],
            cwd=norm(str(cwd)), exit_code=process.returncode, stdout=norm(process.stdout),
            stderr=norm(process.stderr), **({'stdin': stdin} if stdin is not None else {})))
        save()
        assert process.returncode == 0 and not process.stderr, (label, process.stdout, process.stderr)
        return process.stdout

    try:
        run('lean-version', [lake, 'env', 'lean', '--version'], cwd=CORE)
        for world, group in groups.items():
            key = '-'.join(map(str, world))
            directory = out / key
            directory.mkdir()
            report['environments'][key] = dict(zip(
                ('refused_open', 'first_owner_refuses', 'second_owner_refuses', 'provider_behavior'), world))
            text = (HERE / 'scripted.vive.in').read_text()
            substitutions = {'@CHOICE_IMPORT@': os.path.relpath(
                CORE / 'bench/resource/escaping-choice/choice.vive', directory),
                '@FAIL_OPEN@': str(world[0]), '@FAIL_FIRST_OWNER@': str(world[1]),
                '@FAIL_SECOND_OWNER@': str(world[2]), '@BEHAVIOR@': str(world[3])}
            for old, new in substitutions.items():
                assert old in text
                text = text.replace(old, new)
            assert '@' not in text
            provider = directory / 'provider.vive'
            provider.write_text(text)
            control = directory / 'control.vive'
            control.write_text((HERE / 'control.vive').read_text())
            for strategy in ('inline', 'shared', 'core'):
                label = key + '-' + strategy
                source, entry = control, 'observe'
                if strategy != 'core':
                    source, entry = directory / (strategy + '.vive'), 'surface_export'
                    mapping = directory / (strategy + '.json')
                    run(label + '-emit', [ROOT / 'surface/vive', 'emit-core-export', HERE / 'client.vive',
                        '--core-library', provider, '--core-query', 'compiled', '--lake', lake,
                        '--entry', 'run', '--calls', strategy, '--output', source, '--map', mapping])
                    assert json.loads(mapping.read_text())['mappings']
                run(label + '-check', [CORE / '.lake/build/bin/vive', 'check', source])
                stdin = ''.join(input_row(case) + '\n' for case in group)
                raw = run(label + '-reference', [lake, 'env', 'lean', '--run', HERE / 'Trace.lean',
                                                source, entry], stdin=stdin, cwd=CORE)
                observed = [decode_reference(line) for line in raw.splitlines()]
                assert observed == [expected_reference(case) for case in group], (label, observed)
                report['runs'].append(dict(environment=key, strategy=strategy,
                    cases=[case['id'] for case in group], receipt=label + '-reference'))
        report.update(status='passed', cases=len(cases), reference_observations=3*len(cases),
                      foreign_leaves=False)
        save()
        print(f'PASS: {3*len(cases)} scripted Reference observations; {len(groups)} finite environments')
    except BaseException:
        report['status'] = 'failed'
        save()
        raise


if __name__ == '__main__':
    main()
