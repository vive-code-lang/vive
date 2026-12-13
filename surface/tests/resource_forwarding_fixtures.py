"""Materialize frozen resource-forwarding sources without rewriting expectations."""
import json
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent/'modules/resource-forwarders'
ROOT = HERE.parents[3]
CORPUS = json.loads((HERE/'corpus.json').read_text())


def fixture(work, variant='alias', draft=None):
    from surface.tests.modules.resources import replay as files

    directory = work / HERE.relative_to(ROOT)
    if draft is None:
        _, provider = files.stage(work)
        directory.mkdir()
        for path in HERE.glob('*.vive'):
            shutil.copyfile(path, directory / path.name)
        shutil.copyfile(HERE / (variant + '.vive'), directory / 'alias.vive')
    else:
        from scripts.migrate491.build import REVISION
        from scripts.migrate491.driver import main as migrate
        sources = [HERE.relative_to(ROOT), CORPUS['dependencies'], files.MATRIX['provider']]
        archive = subprocess.check_output(['git', 'archive', REVISION, *sources], cwd=ROOT)
        subprocess.run(['tar', '-xf', '-'], cwd=work, input=archive, check=True)
        # The original client expects its bridge and private workers side by side.
        original = directory
        directory = work / CORPUS['dependencies']
        provider = work / files.MATRIX['provider']
        shutil.copyfile(original / (variant + '.vive'), directory / 'alias.vive')
        shutil.copyfile(original / ('bridge-' + variant + '.vive'), directory / 'bridge.vive')
        options = ['--write', str(directory / 'alias.vive'), '--core-library', str(provider)]
        if migrate(options, draft=draft, vive=ROOT / 'vive'):
            raise RuntimeError('draft forwarding client needs review')
        shutil.copyfile(files.HERE / 'words.vive', directory / 'words.vive')
        shutil.copyfile(HERE / 'observe.vive', directory / 'observe.vive')
    return directory / 'observe.vive', provider


def cases_for(entry):
    cases = json.loads((ROOT/CORPUS['oracle']).read_text())['cases'] + CORPUS['additional_cases']
    flow = CORPUS['entries'][entry]
    return [case for case in cases if flow is None or case['inputs'][0] == flow]


def inputs_for(entry, case):
    return case['inputs'] if CORPUS['entries'][entry] is None else case['inputs'][1:]
