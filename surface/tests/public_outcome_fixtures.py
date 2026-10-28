"""Materialize public-outcome fixtures without deriving expected behavior."""
import json
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent/'public-outcomes'
CORPUS = json.loads((HERE/'cases.json').read_text())


def fixture(directory):
    directory = Path(directory); directory.mkdir(parents=True, exist_ok=True)
    for source in HERE.glob('*.vive'):
        shutil.copy(source, directory/source.name)
    return directory/'entry.vive'


def refused(directory, case):
    path = fixture(directory); path.write_text(case['source'])
    for name, source in case.get('files', {}).items():
        (path.parent/name).write_text(source)
    return path


def promoted(directory, case):
    origin = ROOT/case['file']
    corpus = json.loads(origin.read_text())
    original = next(row for row in corpus.get('rejected', corpus.get('cases', []))
                    if row['id'] == case['id'])
    directory = Path(directory); directory.mkdir(parents=True, exist_ok=True)
    for source in origin.parent.glob('*.vive'):
        shutil.copy(source, directory/source.name)
    for name, source in original.get('files', {}).items():
        (directory/name).write_text(source)
    entry = directory/'entry.vive'; entry.write_text(original['source'])
    return entry


def wanted(case):
    return dict(inputs=case['inputs'], ok=case['expected']['status']=='returned',
                words=case['expected']['words'], fault=None)
