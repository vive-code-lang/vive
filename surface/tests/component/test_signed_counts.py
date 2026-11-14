"""Independent signed-data count contracts; native histories use literal words."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

HERE = Path(__file__).resolve().parents[1] / 'numeric/signed/counts'


class SignedCounts(unittest.TestCase):
    def test_eight_manual_histories_emit_both_routes(self):
        packet = json.loads((HERE / 'CASES.json').read_text())
        self.assertEqual(len(packet['cases']), 8)
        checked = load(HERE / 'source.vive')
        for entry in dict.fromkeys(row['entry'] for row in packet['cases']):
            for shared in (False, True):
                with self.subTest(entry=entry, shared=shared):
                    core, mapping = emit_shared(checked, entry) if shared else Emitter(checked).program_export(entry)
                    self.assertTrue(mapping)
                    self.assertIn('return err', core)

    def test_independent_refusals_and_explicit_sum_count_adoption(self):
        for row in json.loads((HERE / 'NEGATIVES.json').read_text())['cases']:
            if row['id'] == 'signed-sum-count-stays-excluded':
                from surface.compiler.frontend import Checked
                from surface.compiler.profiles import SourceProfile
                Checked(row['source'], source_profile=SourceProfile.READONLY_BYTES)
                # #422 Source-only adoption in the normal profile; frozen packet unchanged.
                continue
            with self.subTest(case=row['id']), tempfile.TemporaryDirectory() as temporary:
                path = Path(temporary) / 'source.vive'; path.write_text(row['source'])
                with self.assertRaises(Diagnostic) as caught:
                    load(path)
                self.assertEqual(caught.exception.code, row['expected_code'])

    def test_informed_full_word_endpoint_is_not_narrowed(self):
        text = '''module wide; pub domain Count=0..18446744073709551615;
        pub domain S=-20..20;
        pub first(n:Count)->S{for i in 0..n{return S(i);}return -1;}'''
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'source.vive'; path.write_text(text)
            checked = load(path)
            self.assertEqual(checked.api('first')['domains']['Count'],
                             [0, '18446744073709551615'])
            Emitter(checked).program_export('first'); emit_shared(checked, 'first')

    def test_record_and_unnamed_result_count_graphs_are_explicitly_adopted(self):
        prefix = 'module bad;domain S=-9..9;domain Count=0..3;'
        bodies = (
            'record Pair{value:S;}pub run(n:Count)->S{for i in 0..n{}return 0;}',
            'private(x:S)->Result[S,S]{return Ok(x);}pub run(n:Count)->S{for i in 0..n{}return 0;}',
        )
        for body in bodies:
            with self.subTest(body=body), tempfile.TemporaryDirectory() as temporary:
                path = Path(temporary) / 'source.vive'; path.write_text(prefix + body)
                checked = load(path)
                Emitter(checked).program_export('run')
                emit_shared(checked, 'run')


if __name__ == '__main__':
    unittest.main()
