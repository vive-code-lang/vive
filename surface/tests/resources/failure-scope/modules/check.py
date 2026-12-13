#!/usr/bin/env python3
"""Replay both imported cleanup policies with physical and scripted providers."""
import argparse
from collections import defaultdict
from importlib import import_module
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT / 'core'
sys.path.insert(0, str(ROOT))
fixtures = import_module('surface.tests.resources.failure-scope.modules.fixtures')
scopes = import_module('surface.tests.resources.failure-scope.check')
native, reference, BASE = scopes.native, scopes.reference, scopes.BASE


def stage(work, draft=None):
    """Keep source imports relative to their declaring file in an isolated tree."""
    client = work / HERE.relative_to(ROOT)
    client.mkdir(parents=True)
    provider = work / BASE.relative_to(ROOT) / 'provider.vive'
    peer = work / native.PEER.relative_to(ROOT)
    nodes = [provider, peer / 'choice.vive', peer / 'handles.vive']
    if draft is None:
        for target in nodes:
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / target.relative_to(work), target)
        for file in HERE.glob('*.vive'):
            shutil.copyfile(file, client / file.name)
    else:
        from scripts.migrate491.build import REVISION
        from scripts.migrate491.driver import main as migrate
        archive = subprocess.check_output(['git', 'archive', REVISION, *(p.relative_to(work) for p in nodes)],
                                          cwd=ROOT)
        subprocess.run(['tar', '-xf', '-'], input=archive, cwd=work, check=True)
        entry = fixtures.write(client)
        if migrate(['--write', str(entry), '--core-library', str(provider)], draft=draft, vive=ROOT / 'vive'):
            raise RuntimeError('draft resource modules need review')
        shutil.copyfile(HERE / 'observe.vive', client / 'observe.vive')
    return client / 'observe.vive', provider, peer


def script(provider, peer, world, malformed=False):
    text = (BASE / 'scripted.vive.in').read_text()
    text = text.replace('@CHOICE_IMPORT@', os.path.relpath(peer / 'choice.vive', provider.parent))
    for key, value in zip(('FAIL_OPEN', 'FAIL_FIRST_OWNER', 'FAIL_SECOND_OWNER', 'BEHAVIOR'), world, strict=True):
        text = text.replace('@' + key + '@', str(value))
    provider.write_text(scopes.bad_finalizer(text) if malformed else text)


def check_native(work, source, provider, peer, policy, rows):
    generated = subprocess.check_output([CORE / '.lake/build/bin/nativeC', 'export', source, policy,
                                         'vive_observe', '--trust-foreign-module', provider,
                                         '--trust-foreign-module', peer / 'handles.vive'])
    (work / 'generated.c').write_bytes(generated)
    lines = []
    for row in rows:
        variant = row.get('provider_variant', 'original')
        behavior = 0 if variant == scopes.BAD else native.VARIANTS[variant]
        lines.append(' '.join(map(str, [*row['input'], behavior])))
    for mode, flags in native.MODES.items():
        binary = work / mode
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', *flags, '-I', CORE / 'runtime',
                        '-I', native.PEER, '-I', work, BASE / 'host.c', BASE / 'provider.c',
                        '-o', binary], check=True)
        output = subprocess.check_output([binary], input='\n'.join(lines), text=True)
        for row, line in zip(rows, output.splitlines(), strict=True):
            actual = native.decode(line)
            assert actual == row['expected'], (policy, mode, row['id'], actual, row['expected'])


def check_reference(source, provider, peer, policy, malformed, rows):
    worlds = defaultdict(list)
    for row in rows:
        model = dict(row, provider_variant='original') if malformed else row
        worlds[reference.environment(model)].append(row)
    for world, cases in worlds.items():
        script(provider, peer, world, malformed)
        result = subprocess.check_output(['lake', 'env', 'lean', '--run', BASE / 'Trace.lean', source, policy],
                                         cwd=CORE, env={**os.environ, 'VIVE_LIBRARY_ROOT': str(ROOT)},
                                         input='\n'.join(map(reference.input_row, cases)), text=True)
        for row, line in zip(cases, result.splitlines(), strict=True):
            actual = reference.decode_reference(line)
            want = reference.expected_reference(row)
            assert actual == want, (policy, 'Reference', row['id'], actual, want)


def replay(work, draft=None):
    source, provider, peer = stage(work, draft)
    physical = provider.read_text()
    for policy, cases in scopes.corpus()[0].items():
        groups = defaultdict(list)
        for case in cases:
            groups[case.get('provider_variant') == scopes.BAD].append(case)
        for malformed, rows in groups.items():
            provider.write_text(scopes.bad_finalizer(physical) if malformed else physical)
            check_native(work, source, provider, peer, policy, rows)
            check_reference(source, provider, peer, policy, malformed, rows)
        print(f'PASS {policy}, {len(cases)} Reference / {len(cases) * len(native.MODES)} native')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--migrated', action='store_true', help='migrate the draft library and both scoped clients')
    options = parser.parse_args()
    from scripts.migrate491.build import observer
    with tempfile.TemporaryDirectory() as directory:
        replay(Path(directory), observer() if options.migrated else None)
