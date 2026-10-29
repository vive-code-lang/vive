"""Replay the peer failure-scope holdouts with checked Surface and Core tools."""
import argparse
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--bin-dir', type=Path, help='Core .lake/build/bin')
    parser.add_argument('--lean', default='lean', help='matching Lean executable')
    args = parser.parse_args()
    root = args.repo.resolve()
    tools = (args.bin_dir or root/'core/.lake/build/bin').resolve()
    output = args.out.resolve()
    output.mkdir(parents=True, exist_ok=False)
    env = {**os.environ, 'LEAN_PATH': str(tools.parent/'lib/lean')}
    sys.path.insert(0, str(root))
    check = importlib.import_module('surface.tests.resources.failure-scope.check')
    cases = json.loads((HERE/'holdouts.json').read_text())
    base = root/'surface/tests/resources/stored-choice/lossless'
    scope = root/'surface/tests/resources/failure-scope'
    peer = root/'core/bench/resource/escaping-choice'
    _, forms = check.corpus()
    commands, observed = [], []

    def run(label, argv, stdin=None):
        argv = list(map(str, argv))
        proc = subprocess.run(argv, cwd=root, env=env, input=stdin, capture_output=True,
                              text=True, timeout=90)
        commands.append(dict(label=label, argv=argv, stdin=stdin, status=proc.returncode,
                             stdout=proc.stdout, stderr=proc.stderr))
        (output/'commands.json').write_text(json.dumps(commands, indent=2)+'\n')
        if proc.returncode:
            raise RuntimeError(f'{label}: {proc.stderr or proc.stdout}')
        return proc.stdout

    def change(text, mutation):
        old, new = mutation['old'], mutation['new']
        if text.count(old) != 1:
            raise ValueError('The pinned provider edit does not select exactly one procedure.')
        return text.replace(old, new)

    def program(directory, provider, policy, strategy):
        source = directory/'emitted.vive'
        if strategy == 'manual':
            control = base/'control.vive' if policy == 'replace' else scope/'control-keep.vive'
            imp = 'import '+os.path.relpath(provider, directory)
            source.write_text(control.read_text().replace('import provider.vive', imp))
            return source, 'observe'
        key = cases['source_forms'][policy]
        client = directory/'client.vive'
        client.write_text(forms[key]['source'])
        interface = directory/'interface.json'
        interface.write_text(run('interface', [tools/'declarations', provider]))
        emitted = json.loads(run('Surface expansion', [sys.executable, scope/'emit.py', client,
            '--provider', provider, '--interface', interface, '--output', source, '--calls', strategy]))
        assert emitted['report']['ordinary_custody_rechecked'] and not emitted['report']['public_admission']
        return source, 'surface_export'

    def observe(receiver, policy, strategy, cases_for_run, stdout, expectation):
        lines = stdout.splitlines()
        assert len(lines) == len(cases_for_run)
        for case, line in zip(cases_for_run, lines):
            assert line == case[expectation], (case['id'], receiver, line, case[expectation])
            observed.append(dict(receiver=receiver, policy=policy, strategy=strategy,
                                 case=case['id'], stdout=line))

    for variant, mutation in cases['mutations'].items():
        selected = [case for case in cases['cases'] if case['mutation'] == variant]
        for policy in cases['source_forms']:
            for strategy in ('inline', 'shared', 'manual'):
                directory = output/f'{variant}-{policy}-{strategy}'
                directory.mkdir()
                provider = directory/'provider.vive'
                native_text = check.moved_imports((base/'provider.vive').read_text(), base, directory)
                provider.write_text(change(native_text, mutation))
                source, entry = program(directory, provider, policy, strategy)
                c = run('Core export', [tools/'nativeC', 'export', source, entry, 'vive_observe',
                    '--trust-foreign-module', peer/'handles.vive', '--trust-foreign-module', provider])
                (directory/'generated.c').write_text(c)
                stdin = ''.join(case['native_stdin']+'\n' for case in selected)
                for cc in ('gcc', 'clang-18'):
                    exe = directory/cc
                    run('compile native host', [cc, '-std=c11', '-O2', '-I', root/'core/runtime',
                        '-I', peer, '-I', directory, base/'host.c', base/'provider.c', '-o', exe])
                    observe(cc, policy, strategy, selected, run('physical host', [exe], stdin),
                            'expected_native_stdout')
                worlds = {}
                for case in selected:
                    world = tuple(sorted(case['reference_world'].items()))
                    worlds.setdefault(world, []).append(case)
                for number, (world, members) in enumerate(worlds.items()):
                    sub = directory/f'reference-{number}'
                    sub.mkdir()
                    scripted = (base/'scripted.vive.in').read_text()
                    scripted = scripted.replace('@CHOICE_IMPORT@', os.path.relpath(peer/'choice.vive', sub))
                    for key, value in world:
                        scripted = scripted.replace('@'+key+'@', str(value))
                    ref_provider = sub/'provider.vive'
                    ref_provider.write_text(change(scripted, mutation))
                    source, entry = program(sub, ref_provider, policy, strategy)
                    stdin = ''.join(case['reference_stdin']+'\n' for case in members)
                    reference_args = [args.lean, '--run', base/'Trace.lean', source, entry]
                    observe('reference', policy, strategy, members, run('reference', reference_args, stdin),
                            'expected_reference_stdout')
    assert len(observed) == 108
    (output/'observed.json').write_text(json.dumps(observed, indent=2)+'\n')
    print('72 native and 36 Reference observations matched the frozen stdout.')


if __name__ == '__main__':
    main()
