#!/usr/bin/env python3
"""Replay two-file histories, joined exits and a transition of the inner owner."""
import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))

from surface.tests.modules.resources import replay as files

CASES = {'program.vive': 'cases.json', 'joins.vive': 'join-cases.json',
         'transitions/program.vive': 'transitions/cases.json'}


def stage(work, client):
    relative = HERE.relative_to(ROOT)
    directory = work / relative
    provider = directory / 'library.vive'
    source = directory / client
    files.stage(work)
    (directory / 'transitions').mkdir()
    for name in (*CASES, 'transitions/library.vive'):
        shutil.copyfile(HERE / name, directory / name)
    # The domains and Report are private. Observe them inside their module.
    shutil.copyfile(files.HERE / 'words.vive', source.with_name('words.vive'))
    first, _, rest = source.read_text().partition('\n')
    source.write_text(first + '\nimport words (ReportWords)\n' + rest + """
instantiate ReportWords convert Report
pub fn observe(flow value:word) -> tag first second third:word
  return convert(run(Flow(flow), Value(value))?)?
""")
    cases = json.loads((HERE / CASES[client]).read_text())['cases']
    return source, provider, cases


def scripted(program, provider, cases):
    files.scripted(program, provider, (('observe', case['inputs'], case) for case in cases))


def control(work):
    program, provider, cases = stage(work, 'transitions/program.vive')
    body = provider.with_name('program.vive')
    body.write_text(body.read_text().replace('mode := word(flow)', 'mode := 0'))
    rows = {case['id']: case for case in cases}
    original = rows['retained-refusal-zero']
    changed = rows['transferred-owner']['expected']
    assert changed != original['expected']
    case = {**original, 'expected': changed}
    files.check_native(work, program, provider, 'observe', [case], profiles=['O2'])
    scripted(program, provider, [case])
    print('PASS forced transfer, 1 Reference / 1 native')


def replay(work):
    for i, client in enumerate(CASES):
        path = work / str(i)
        path.mkdir()
        program, provider, cases = stage(path, client)
        files.check_native(path, program, provider, 'observe', cases)
        scripted(program, provider, cases)
        print(f'PASS {client}, {len(cases)} Reference / {len(cases) * len(files.PROFILES)} native')
    control(work / 'mutated')


if __name__ == '__main__':
    argparse.ArgumentParser(description=__doc__).parse_args()
    with tempfile.TemporaryDirectory() as temp:
        replay(Path(temp))
