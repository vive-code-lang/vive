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
            for operation in ('check', 'authoring-sites'):
                with self.assertRaises(Diagnostic) as caught:
                    request(operation, **self.fields(source=source))
                errors.append(caught.exception.record())
            self.assertEqual(*errors)


class ScopeOriginIndex(_SourceFixture):
    def test_all_literal_facts_visible_bindings_and_complete_inventories(self):
        count = 0
        for fixture, expected in ORACLE['fixtures'].items():
            report = self.sites(fixture)
            with self.subTest(fixture=fixture):
                self.assertCountEqual([{key: row[key] for key in ('file', 'ordinal', 'name_span', 'name')}
                                       for row in report['functions']], expected['functions'].values())
                self.assertCountEqual(report['bindings'], expected['bindings'].values())
                self.assertCountEqual([site_ref(row) for row in report['statements']], expected['statements'].values())
            for row in ORACLE['positives']:
                if row['fixture'] != fixture:
                    continue
                with self.subTest(record=row['id']):
                    selected, = [item for item in report['statements'] if site_ref(item) == row['expected']['site']]
                    # The pilot's status and transport-boundary prose belonged to its wire envelope.
                    expected_facts = {k: v for k, v in row['expected'].items()
                                      if k not in ('status', 'boundary', 'site')}
                    self.assertEqual({k: selected[k] for k in expected_facts}, expected_facts)
                    self.assertEqual(selected['visible'], row['expected_visible'])
                count += 1
        self.assertEqual(count, 29)

    def test_edit_rechecks_locations_under_the_same_logical_filename(self):
        old = self.sites()
        shifted = self.sites(source='\n' + self.source())
        before = [site_ref(row) for row in old['statements']]
        after = [site_ref(row) for row in shifted['statements']]
        self.assertEqual(len(before), len(after))
        for a, b in zip(before, after):
            self.assertEqual((a['kind'], a['ordinal']), (b['kind'], b['ordinal']))
            line, col, end_line, end_col = a['head_span']
            self.assertEqual(b['head_span'], [line + 1, col, end_line + 1, end_col])
        self.assertEqual(self.sites(), old)

    def test_resource_nominal_and_file_label_are_structural(self):
        source = self.source().replace('Reader', 'Handle')
        interface = json.loads(json.dumps(self.reader).replace('"Reader"', '"Handle"'))
        report = self.sites(source=source, filename='renamed.vive', interface=interface)
        self.assertTrue(any(binding['type'] == 'Handle' for binding in report['bindings']))
        self.assertEqual({function['file'] for function in report['functions']}, {'renamed.vive'})

    def test_deep_accepted_scope_and_first_overflow(self):
        source = (ROOT / 'surface/tests/pattern-in-scope/sources/pattern/keep.vive').read_text()
        marker = '  using keep h := open_reader();\n'
        def expanded(count):
            return source.replace(marker, marker + ''.join(f'  p{n} := read_reader(h)?;\n' for n in range(count)), 1)
        accepted = request('inspect', **self.fields(source=expanded(625)))
        self.assertEqual(accepted['failure_scope_report']['scope_cost'], 8184)
        report = self.sites(source=expanded(625))
        self.assertTrue(any(s['function']['name'] == 'run' and s['ordinal'] == 0
                            for s in report['statements']))
        for operation in ('check', 'authoring-sites'):
            with self.subTest(operation=operation):
                with self.assertRaises(Diagnostic) as caught:
                    request(operation, **self.fields(source=expanded(626)))
                error = caught.exception
                self.assertEqual((error.code, error.token.line, error.token.column), ('S_LIMIT', 646, 24))
