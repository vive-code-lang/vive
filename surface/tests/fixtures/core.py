"""Run Core admission and use its declarations as real Surface providers."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Provider

BIN = Path(__file__).resolve().parents[3] / 'core/.lake/build/bin'


def _run(tool, option, path):
    run = subprocess.run([BIN / tool, option, path], capture_output=True, text=True, timeout=120)
    if run.returncode:
        raise AssertionError(f'{tool} {option} {path} exited with {run.returncode}\n{run.stdout}{run.stderr}')
    return run.stdout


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
