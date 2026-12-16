#!/usr/bin/env python3
"""Replay the nested-file histories through two clients and two private workers."""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
sys.path.insert(0, str(ROOT))

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.modules.replay import PROFILES
from surface.tests.resources.nested.model import provider_arguments, source as model

MATRIX = json.loads((HERE / 'corpus.json').read_text())
CASES = json.loads((ROOT / MATRIX['oracle']).read_text())['cases']


def stage(work):
    directory = work / HERE.relative_to(ROOT)
    provider = work / MATRIX['provider']
    directory.mkdir(parents=True)
    provider.parent.mkdir(parents=True)
    for path in HERE.glob('*.vive'):
        shutil.copyfile(path, directory / path.name)
    shutil.copyfile(ROOT / MATRIX['provider'], provider)
    return directory / 'observe.vive', provider


def check_native(work, program, provider, entry, cases=CASES, adapter='', profiles=PROFILES):
    unit = work / 'unit.c'
    image = work / 'observer'
    export = [CORE / '.lake/build/bin/nativeC', 'export', program, entry,
              'vive_bound' if adapter else 'vive_nested', '--trust-foreign-module', provider]
    unit.write_bytes(subprocess.check_output(export) + adapter.encode())
    for mode in profiles:
        flags = PROFILES[mode]
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', *flags, '-fno-sanitize-recover=all',
                        '-I', CORE / 'runtime', unit, ROOT / MATRIX['observer'], '-o', image], check=True)
        for case in cases:
            data = subprocess.check_output([image, *map(str, provider_arguments(case))])
            got = json.loads(data)
            assert got == case['expected'], (entry, mode, case['id'], got, case['expected'])


def scripted(program, provider, trials):
    worlds = defaultdict(list)
    for entry, inputs, case in trials:
        expected = case['expected']
        result = expected['words'] if expected['status'] == 'returned' else None
        worlds[tuple(provider_arguments(case)[2:])].append((case, Call(entry, tuple(inputs), result)))
    for rows in worlds.values():
        provider.write_text(model(rows[0][0]['provider']))
        check_calls(program, [call for _, call in rows], CORE)


def check_model(program, provider, cases):
    scripted(program, provider, ((entry, case['inputs'], case)
                                 for entry in MATRIX['entries'] for case in cases))


def replay(work):
    program, provider = stage(work)
    physical = provider.read_bytes()
    roots = {name: program.with_name(name).read_bytes() for name in MATRIX['roots']}
    for root, client in roots.items():
        program.with_name('entry.vive').write_bytes(client)
        provider.write_bytes(physical)
        for entry in MATRIX['entries']:
            check_native(work, program, provider, entry)
        check_model(program, provider, CASES)
        count = len(MATRIX['entries']) * len(CASES)
        print(f'PASS {root}, {count} Reference / {count * len(PROFILES)} native')


if __name__ == '__main__':
    argparse.ArgumentParser(description=__doc__).parse_args()
    with tempfile.TemporaryDirectory() as directory:
        replay(Path(directory))
