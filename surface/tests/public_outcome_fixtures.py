"""Materialize public-outcome fixtures without deriving expected behavior."""
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent/'public-outcomes'
CORPUS = json.loads((HERE/'cases.json').read_text())


def fixture(directory):
    directory = Path(directory); directory.mkdir(parents=True, exist_ok=True)
    for source in HERE.glob('*.vive'):
        shutil.copy(source, directory/source.name)
    return directory/'entry.vive'


def wanted(case):
    return dict(inputs=case['inputs'], ok=case['expected']['status']=='returned',
                words=case['expected']['words'], fault=None)
