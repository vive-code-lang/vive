"""R3 Source admission against frozen cases and real historical query metadata.

The native Surface frontend consumes declaration snapshots. A separate runtime
receiver exercises the real provider and compiled application.
"""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, check, export, load

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/collections/counted'


def candidate(row, rows):
    if 'full_source' in row:
        return row['full_source']
    if 'same_edits_as' in row:
        return candidate(next(c for c in rows if c['id'] == row['same_edits_as']), rows)
    text = (PACKET / 'candidate.vive').read_text()
    for edit in row.get('edits', []):
        if text.count(edit['old']) != 1:
            raise ValueError('frozen edit must match exactly once: ' + row['id'])
        text = text.replace(edit['old'], edit['new'])
    if 'helper_before_run' in row:
        text = text.replace('pub run(', row['helper_before_run'] + 'pub run(', 1)
    return text + row.get('append_function', '')


class CountInstances(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.packet = json.loads((PACKET / 'cases.json').read_text())
        receipt = json.loads(gzip.decompress((ROOT /
            'docs/research/results/surface-count-resource/prerequisites.json.gz').read_bytes()))
        cls.interfaces = {row['label'].split('-provider-snapshot')[0]: json.loads(row['stdout'])['interface']
                          for row in receipt['commands'] if row['label'].endswith('-provider-snapshot')}

    def library(self, provider=None):
        path = ROOT / (provider or 'core/std/owned_vector.vive')
        label = {'reader.vive': 'X1', 'reader-and-scalar.vive': 'X2'}.get(path.name, 'X3')
        return Provider.for_source(path, deepcopy(self.interfaces[label]))

    def check(self, text, library=None):
        return load(PACKET / 'candidate.vive', library or self.library(), source=text)

    def test_original_and_seven_additions_admit(self):
        checked = self.check((PACKET / 'candidate.vive').read_text())
        control = load(ROOT / 'surface/tests/collections/direct/candidate.surface.vive', self.library())
        self.assertEqual(checked.api(), control.api())
        for row in self.packet['accepted']:
            with self.subTest(case=row['id']):
                actual = self.check(candidate(row, self.packet['accepted']))
                self.assertEqual(actual.api(), control.api())

    def test_frozen_refusals_with_explicit_scalar_outcome_adoption(self):
        for row in self.packet['refused']:
            with self.subTest(case=row['id']):
                if row['id'] == 'R01-constructor-inside-owner-free-zero-loop':
                    # Preserve the R3 forecast. S-OWNER-014 separately admits
                    # this exact private-family, fully settled Report probe.
                    self.assertEqual(row['expected_code'], 'S_RESOURCE')
                    checked = self.check(candidate(row, self.packet['refused']))
                    api = checked.api('probe')
                    self.assertEqual(api['functions']['probe']['result'], 'Report')
                    self.assertEqual(api['sums']['Report'], [
                        ['Complete', ['Total', 'Item', 'Count']], ['OpenRefused', []],
                        ['PushRefused', ['Total', 'Item', 'Count']],
                        ['ReleaseRefused', ['Total', 'Item', 'Count']]])
                    with tempfile.TemporaryDirectory() as directory:
                        provider = self.library()
                        provider.options['outputDirectory'] = directory
                        checked = self.check(candidate(row, self.packet['refused']), provider)
                        for mode in ('inline', 'shared'):
                            source, _ = export(checked, 'probe', calls=mode)
                            path = Path(directory)/(mode+'.vive')
                            path.write_text(source)
                            result = subprocess.run([
                                ROOT/'core/.lake/build/bin/vive', 'check', path],
                                capture_output=True, text=True, timeout=120)
                            self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    continue
                with self.assertRaises(Diagnostic) as caught:
                    self.check(candidate(row, self.packet['refused']), self.library(row.get('provider')))
                self.assertEqual(caught.exception.code, row['expected_code'])

    def test_fully_explicit_reader_neighbor_admits(self):
        row = self.packet['admission_controls'][0]
        seed = next(c for c in self.packet['refused'] if c['id'] == row['source_from'])
        text = candidate(seed, self.packet['refused'])
        old, new = row['replace_once']
        self.assertEqual(text.count(old), 1)
        actual = self.check(text.replace(old, new), self.library(seed['provider']))
        self.assertEqual(actual.api('run')['functions']['run']['result'], 'Count')

    def test_in_memory_source_preserves_marker_location_and_explicit_family_refusal(self):
        row = next(c for c in self.packet['refused'] if c['id'].startswith('R09-'))
        text = candidate(row, self.packet['refused'])
        with self.assertRaises(Diagnostic) as caught:
            check(text, self.library(), source_profile='readonly-bytes')
        self.assertEqual(caught.exception.code, 'S_SCOPE')
        self.assertIn('explicit resource instances', caught.exception.message)
        line, column = caught.exception.token.line, caught.exception.token.column
        self.assertTrue(text.splitlines()[line - 1][column - 1:].startswith('using '))

    def test_scalar_target_does_not_exclude_ordinary_R2_scope(self):
        # Separately informed review control; not one of the original cases.
        source = '''module ordinary_scope_scalar_target;
        domain Count=0..4; domain Done=0..0; domain Code=0..63;
        resource Reader using close_reader;
        open_reader()->Result[Reader,Code];
        close_reader(take reader:Reader)->Result[Done,Code];
        unused(value:Count)->Result[Count,Code] = scalar_probe;
        pub run(limit:Count)->Result[Count,Code] {
          using keep h := open_reader();
          for i in 0..limit {}
          done := close_reader(h)?;
          return Ok(0);
        }'''
        library = self.library('surface/tests/resources/count-iteration/representations/providers/reader-and-scalar.vive')
        checked = self.check(source, library)
        self.assertTrue(checked.observation['failure_scope_report']['public_admission'])
        self.assertEqual(checked.api('run')['functions']['run'], {
            'parameters': [['limit', 'Count']], 'result': {'Result': ['Count', 'Code']}})


if __name__ == '__main__':
    unittest.main()
