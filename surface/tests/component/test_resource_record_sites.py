"""Record word copies need exact pure-site and ordinary-duty authority."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from benchmarks.build import lake_for
from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/resources/record-match-sites'
FENCES = json.loads((PACKET / 'FENCES.json').read_text())


def source(spec, folder):
    if isinstance(spec, str):
        return spec
    if 'source' in spec:
        return spec['source']
    text = (folder / spec['base']).read_text()
    for edit in spec['edits']:
        if text.count(edit['old']) != edit['count']:
            raise AssertionError('frozen edit count differs')
        text = text.replace(edit['old'], edit['new'])
    return text


class ResourceRecordSites(unittest.TestCase):
    core_admits = previous.UnchangedScalarMatch.core_admits
    provider = previous.UnchangedScalarMatch.provider

    def test_both_forms_keep_exact_scalar_API_and_checked_Core(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            library = self.provider(ROOT / 'surface/tests/resources/stack-four/library.vive', directory)
            literal = json.loads((PACKET / 'API-SELECTION.json').read_text())['entries']['run']
            expected = dict(literal, fingerprint=hashlib.sha256(json.dumps(
                literal, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
            for treatment in ('control', 'candidate'):
                checked = load(PACKET / (treatment + '.vive'), library)
                self.assertEqual(checked.api('run'), expected)
                for mode in ('inline', 'shared'):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    path = directory / (treatment + '-' + mode + '.vive')
                    path.write_text(core)
                    self.core_admits(path)

    def test_controls_precede_consumption_multiple_owner_and_retained_refusals(self):
        rows = [(row, PACKET) for row in FENCES['rows']]
        for item in FENCES['retained_rows']:
            path = ROOT / item['fixture']
            row = next(r for r in json.loads(path.read_text())['rows'] if r['id'] == item['id'])
            self.assertEqual(row['expected_code'], item['expected_code'])
            row = dict(row, provider=row.get('provider', previous.COHORTS[0]['provider']))
            rows.append((row, path.parent))
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            libraries = {}
            for row, folder in rows:
                with self.subTest(case=row['id']):
                    library = None
                    if row.get('provider'):
                        provider = ROOT / row['provider']
                        if provider not in libraries:
                            libraries[provider] = self.provider(provider, directory)
                        library = libraries[provider]
                    path = directory / (row['id'] + '.vive')
                    load(path, library, source=source(row['control'], folder))
                    if row['id'] in ('resource-graph-compound-join', 'resource-graph-outcome-result'):
                        checked = load(path, library, source=source(row['candidate'], folder))
                        for mode in ('inline', 'shared'):
                            core, _ = export(checked, 'run', calls=mode)
                            target = directory / ('adopted-keep-' + row['id'] + '-' + mode + '.vive')
                            target.write_text(core)
                            self.core_admits(target)
                        continue
                    if row['id'] == 'two-live-ordinary-record-site':
                        # S026 adopts this exact frozen count-only exclusion.
                        checked = load(path, library, source=source(row['candidate'], folder))
                        for mode in ('inline', 'shared'):
                            core, _ = export(checked, 'run2', calls=mode)
                            target = directory / ('adopted-record-' + mode + '.vive')
                            target.write_text(core)
                            self.core_admits(target)
                        continue
                    if row['id'] == 'owner-reference-through-borrow':
                        load(path, library, source=source(row['candidate'], folder))
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, library, source=source(row['candidate'], folder))
                    expected = 'S_RESOURCE' if row['id'] == 'consuming-helper-in-record-site' else row['expected_code']
                    self.assertEqual(caught.exception.code, expected)
                    self.assertNotEqual(caught.exception.code, 'S_SYNTAX')

    def test_raw_ownership_requires_metadata_without_poisoning_unrelated_records(self):
        lake = lake_for(ROOT / 'core', None)
        result = subprocess.run([lake, 'env', 'lean', '--run', ROOT / 'surface/tests/modules/composition/Metadata.lean'],
                                cwd=ROOT / 'core', capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
