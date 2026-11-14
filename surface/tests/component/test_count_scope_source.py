"""R2 Source controls against frozen cases and recorded/synthetic metadata.

No Core query, Reference execution or native process may run in this suite.
Actual provider admission and application behavior have separate receivers.
"""
from copy import deepcopy
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.failure_scopes import walk
from surface.compiler.model import Diagnostic
from surface.compiler.modules import load
from surface.compiler.profiles import SourceProfile

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/resources/count-iteration/scopes'
spec = importlib.util.spec_from_file_location('count_scope_case_materializer', PACKET / 'admission.py')
cases = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cases)


class CountScopeSource(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        receipt = json.loads(gzip.decompress((ROOT /
            'docs/research/results/surface-count-resource/prerequisites.json.gz').read_bytes()))
        cls.reader = json.loads(next(row['stdout'] for row in receipt['commands']
            if row['label'] == 'legacy-provider-snapshot'))['interface']

    def setUp(self):
        no_process = patch('subprocess.Popen', side_effect=AssertionError('Source-only test launched a process'))
        no_process.start(); self.addCleanup(no_process.stop)

    def library(self, kind):
        interface = deepcopy(self.reader)
        provider = ROOT / 'surface/tests/resources/count-iteration/preserved/provider.vive'
        if kind == 'lease':
            # Synthetic alpha-renamed input metadata, not a Core observation.
            interface['nominals'][0]['name'] = 'Lease'
            names = dict(open_reader='acquire_lease', read_reader='pulse_lease', close_reader='release_lease')
            for proc in interface['procedures']:
                proc['name'] = names[proc['name']]
                for formal in proc['formals']:
                    if formal['ty'].get('name') == 'Reader':
                        formal['ty']['name'] = 'Lease'
            provider = PACKET / 'providers/lease.vive'
        elif kind == 'retained':
            terminal = deepcopy(next(p for p in interface['procedures'] if p['name'] == 'close_reader'))
            terminal['name'] = 'refuse_close_reader'
            terminal['formals'][0]['err'] = True
            interface['procedures'].append(terminal)
            provider = PACKET / 'providers/retained.vive'
        return CoreLibrary.for_source(provider, interface)

    def checked(self, text, kind='reader', profile=SourceProfile.READONLY_BYTES):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'source.vive'; path.write_text(text)
            return load(path, self.library(kind), source_profile=profile)

    def test_frozen_admission_cases_have_specific_outcomes_and_no_raw_markers(self):
        units = cases.fixture_inventory(lambda revision, name: (ROOT / name).read_bytes())
        self.assertEqual(len(units), 50)
        for unit in units:
            with self.subTest(case=unit['id']):
                code = cases.expected_code(unit, 'candidate')
                if code:
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked(unit['text'], unit['provider'])
                    self.assertEqual(caught.exception.code, code)
                    if unit['category'] == 'marker':
                        self.assertEqual((caught.exception.token.line, caught.exception.token.column), (12, 5))
                else:
                    checked = self.checked(unit['text'], unit['provider'])
                    api = checked.api(); fingerprint = api.pop('fingerprint')
                    self.assertEqual(api, cases.public_api(unit['text'], unit['entries']))
                    self.assertEqual(fingerprint, hashlib.sha256(json.dumps(
                        api, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
                    self.assertTrue(checked.failure_scope_report['ordinary_custody_rechecked'])
                    self.assertFalse(any(n.kind == 'failure_scope' for f in checked.functions.values() for n in walk(f.body)))
                    expected = SourceProfile.READONLY_BYTES if unit['category'] == 'eligible' else SourceProfile.CONTROL
                    self.assertIs(checked.source_profile, expected)

    def test_additional_profile_refusals_remain_specific(self):
        packet = json.loads((PACKET / 'refusals/cases.json').read_text())
        for row in packet['cases']:
            for policy in ('keep', 'replace'):
                with self.subTest(case=row['id'], policy=policy):
                    text = (PACKET / 'refusals' / row['source']).read_text().replace('@POLICY@', policy)
                    if row['id'] == 'N12':
                        adoption = json.loads((PACKET.parent.parent / 'count-four/scopes/ADOPTION.json').read_text())
                        self.assertEqual(row, adoption['original_case'])
                        self.assertEqual(text, adoption['original_source'].replace('@POLICY@', policy))
                        self.checked(text)
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked(text)
                    self.assertEqual(caught.exception.code, row['candidate'])

    def test_raw_control_does_not_gain_count_admission(self):
        text = (PACKET / 'reader.vive.in').read_text().replace('@POLICY@', 'keep')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(text, profile=SourceProfile.CONTROL)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_mixed_count_loops_locate_the_marker_and_legacy_while_stays_compatible(self):
        header = '''module mixed_loop_marker;
domain Count=0..1; domain Total=0..255; domain Code=0..63; domain Done=0..0;
resource Reader using close_reader;
open_reader()->Result[Reader,Code];
close_reader(take reader:Reader)->Result[Done,Code];
pub run()->Result[Total,Code]{
'''
        for policy in ('keep', 'replace'):
            marker = 'using ' + policy + ' unused:=open_reader();'
            for shape, body in (
                ('while-for', '  while true {\n    for i in 0..Count(0) {\n      ' + marker + '\n    }\n    break;\n  }\n'),
                ('for-while', '  for i in 0..Count(0) {\n    while true {\n      ' + marker + '\n    }\n  }\n'),
                ('legacy-while', '  while true {\n    ' + marker + '\n  }\n'),
            ):
                with self.subTest(shape=shape, policy=policy):
                    text = header + body + '  return Ok(0);\n}\n'
                    anchor = marker if shape != 'legacy-while' else 'while true'
                    line, source = next((i, s) for i, s in enumerate(text.splitlines(), 1) if anchor in s)
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked(text)
                    self.assertEqual(caught.exception.code, 'S_SCOPE')
                    self.assertEqual((caught.exception.token.line, caught.exception.token.column),
                                     (line, source.index(anchor) + 1))


if __name__ == '__main__':
    unittest.main()
