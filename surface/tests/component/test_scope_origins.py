"""Checked authored sites and lexical visibility against the frozen manual origin packet."""
import gzip
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load, request


ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/context/scope-origins'
ORACLE = json.loads((PACKET / 'oracle.json').read_text())


class _SourceFixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        receipt = json.loads(gzip.decompress((ROOT /
            'docs/research/results/surface-count-resource/prerequisites.json.gz').read_bytes()))
        snapshot = next(row for row in receipt['commands'] if row['label'] == 'legacy-provider-snapshot')
        cls.reader = json.loads(snapshot['stdout'])['interface']

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)

    def library(self, interface=None):
        return Provider(ROOT / 'surface/tests/pattern-in-scope/provider.vive',
                        self.reader if interface is None else interface)

    def source(self, fixture='before'):
        return (PACKET / ORACLE['fixtures'][fixture]['source_file']).read_text()

    def fields(self, fixture='before', *, source=None, filename=None, interface=None):
        path = self.directory / (filename or ORACLE['fixtures'][fixture]['file'])
        provider = self.library(interface)
        return dict(path=str(path), source=self.source(fixture) if source is None else source,
                    profile='readonly-bytes', provider=str(provider.entry),
                    providerInterface=provider.interface)

    def sites(self, fixture='before', **changes):
        return request('authoring-sites', **self.fields(fixture, **changes))


def site_ref(row):
    return {key: row[key] for key in ('function', 'ordinal', 'head_span', 'kind')}


class ScopeOriginProducer(_SourceFixture):
    def test_native_file_and_source_override_emit_identical_complete_products(self):
        for fixture, expected in ORACLE['fixtures'].items():
            path = self.directory / expected['file']
            source = self.source(fixture)
            path.write_text(source)
            disk = load(path, self.library())
            overlay = load(path, self.library(), source=source)
            self.assertEqual(disk.api(), overlay.api())
            for entry in disk.api()['functions']:
                for calls in ('inline', 'shared'):
                    with self.subTest(fixture=fixture, entry=entry, calls=calls):
                        self.assertEqual(export(disk, entry, calls=calls), export(overlay, entry, calls=calls))

    def test_ordinary_diagnostics_precede_authoring_facts(self):
        invalids = (self.source().replace('Err(work_code)', 'Err(missing)'),
                    'module outside; pub run() -> Bool { return absent; }',
                    self.source().replace('Ok(v) :=', 'Ok(a,b) :='))
        for source in invalids:
            errors = []
    