"""Materialize frozen resource-forwarding sources without rewriting expectations."""
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent/'modules/resource-forwarders'
ROOT = HERE.parents[3]
CORPUS = json.loads((HERE/'corpus.json').read_text())


def fixture(directory, variant='alias'):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    for name in ('worker.vive', 'mirror.vive'):
        shutil.copy(ROOT/CORPUS['dependencies']/name, directory/name)
    shutil.copy(HERE/(variant+'.vive'), directory/'entry.vive')
    shutil.copy(HERE/('bridge-'+variant+'.vive'), directory/'bridge.vive')
    return directory/'entry.vive'


def cases_for(entry):
    cases = json.loads((ROOT/CORPUS['oracle']).read_text())['cases'] + CORPUS['additional_cases']
    flow = CORPUS['entries'][entry]
    return [case for case in cases if flow is None or case['inputs'][0] == flow]


def inputs_for(entry, case):
    return case['inputs'] if CORPUS['entries'][entry] is None else case['inputs'][1:]


def refuse(directory, case):
    entry = fixture(directory)
    target = Path(directory)/case['target']
    source = target.read_text()
    if 'template' in case:
        source = (HERE/case['template']).read_text()
    elif 'append' in case:
        source += '\n'+case['append']
    else:
        before, after = case['replace']
        assert before in source
        source = source.replace(before, after)
    target.write_text(source)
    return entry
