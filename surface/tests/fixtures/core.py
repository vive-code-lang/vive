"""Check Surface exports, replay Core calls and load real provider declarations."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Provider

BIN = Path(__file__).resolve().parents[3] / 'core/.lake/build/bin'


def _run(tool, *args):
    run = subprocess.run([BIN / tool, *args], capture_output=True, text=True, timeout=120)
    if run.returncode:
        raise AssertionError(f'{tool} {args} exited with {run.returncode}\n{run.stdout}{run.stderr}')
    return run.stdout


def collection_rows(path, cases):
    """Replay allocation attempts against one exported worker in Core Reference."""
    arguments = [','.join(map(str, case['inputs'])) + '/' + str(case.get('deny_allocation', -1))
                 for case in cases]
    return [json.loads(line) for line in _run('collectionCases', path, *arguments).splitlines()]


class CoreTestCase(unittest.TestCase):
    @staticmethod
    def core_admits(path):
        _run('vive', 'check', path)

    @classmethod
    def provider(cls, path, directory):
        cls.core_admits(path)
        snapshot = json.loads(_run('declarations', '--snapshot', path))
        return Provider.for_source(path, snapshot['interface'], output_directory=directory)


class ProviderTestCase(CoreTestCase):
    """Share one checked library and its output directory across the class."""
    provider_path: Path

    @classmethod
    def setUpClass(cls):
        cls.directory = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix=f'vive-{cls.__name__}-')))
        cls.library = cls.provider(cls.provider_path, cls.directory)
