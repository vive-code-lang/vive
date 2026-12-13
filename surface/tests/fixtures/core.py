"""Check Surface exports, replay Core calls and load real provider declarations."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Provider, export

BIN = Path(__file__).resolve().parents[3] / 'core/.lake/build/bin'


def _run(tool, *args):
    run = subprocess.run([BIN / tool, *args], capture_output=True, text=True, timeout=120)
    if run.returncode:
        raise AssertionError(f'{tool} {args} exited with {run.returncode}\n{run.stdout}{run.stderr}')
    return run.stdout


def collection_rows(path, cases, *, entry='surface_export'):
    """Replay allocation attempts against a named worker in Core Reference."""
    arguments = [','.join(map(str, case['inputs'])) + '/' + str(case.get('deny_allocation', -1))
                 for case in cases]
    return [json.loads(line) for line in _run('collectionCases', path, '--entry', entry, *arguments).splitlines()]


def provider_interface(path):
    return json.loads(_run('declarations', '--snapshot', path))['interface']


class CoreTestCase(unittest.TestCase):
    @staticmethod
    def core_admits(path):
        _run('vive', 'check', path)

    @classmethod
    def provider(cls, path, directory):
        cls.core_admits(path)
        return Provider.for_source(path, provider_interface(path), output_directory=directory)

    def check_emitted(self, text, directory, label):
        path = directory / f'{label}.vive'
        path.write_text(text)
        self.core_admits(path)

    def check_exports(self, program, directory, label='run', *, entry='run', modes=('inline', 'shared')):
        for mode in modes:
            with self.subTest(entry=entry, calls=mode):
                text, mapping = export(program, entry, calls=mode)
                self.assertTrue(text)
                self.assertTrue(mapping)
                self.check_emitted(text, directory, f'{label}-{mode}')


class ProviderTestCase(CoreTestCase):
    """Share one checked library and its output directory across the class."""
    provider_path: Path

    @classmethod
    def setUpClass(cls):
        cls.directory = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix=f'vive-{cls.__name__}-')))
        cls.library = cls.provider(cls.provider_path, cls.directory)
