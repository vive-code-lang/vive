"""Materialize frozen resource-forwarding sources without rewriting expectations."""
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent/'modules/resource-forwarders'
ROOT = HERE.parents[3]
CORPUS = json.loads((HERE/'corpus.json').read_text())


def fixture(work, variant='alias'):
    from surface.tests.modules.resources import replay as files

    directory = work / HERE.relative_to(ROOT)
    _, provider = files.stage(work)
    directory.mkdir()
    for path in HERE.glob('*.vive'):
        shutil.copyfile(path, directory / path.name)
    shutil.copyfile(HERE / (variant + '.vive'), directory / 'alias.vive')
    return directory / 'observe.vive', provider


def cases_for(entry):
    cases = json.loads((ROOT/CORPUS['oracle']).read_text())['cases'] + CORPUS['additional_cases']
    flow = CORPUS['entries'][entry]
    return [case for case in cases if flow is None or case['inputs'][0] == flow]


def inputs_for(entry, case):
    return case['inputs'] if CORPUS['entries'][entry] is None else case['inputs'][1:]
