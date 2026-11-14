"""Opt-in call planning keeps existing admission, controls and publication."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.call_planning import emit_auto, expansion_counts
from surface.compiler.frontend import Checked, Diagnostic, Emitter, Token
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tools.export_groups import prepare

HERE = Path(__file__).resolve().parents[1] / 'build/call-planning'


class CallPlanning(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = (HERE / 'source.vive').read_text()

    def test_capped_occurrence_counts_and_both_real_selection_paths(self):
        checked = Checked(self.source)
        expected = {'repeat': (4, 'inline', 'within-budget'), 'ordered': (4, 'inline', 'within-budget'),
                    'zero_after': (4, 'inline', 'within-budget'), 'boolean': (3, 'inline', 'within-budget'),
                    'deep6': (128, 'shared', 'inline-limit'), 'deep8': (129, 'shared', 'expansion-limit')}
        for entry, (count, selected, reason) in expected.items():
            with self.subTest(entry=entry):
                counts = expansion_counts(checked, entry)
                self.assertEqual(counts[entry], count)
                self.assertLessEqual(max(counts.values()), 129)
                text, mapping, decision = emit_auto(checked, entry)
                self.assertEqual(decision, dict(selected=selected, reason=reason, expansions_capped=count))
                control = Emitter(checked).program_export(entry) if selected == 'inline' else emit_shared(checked, entry)
                self.assertEqual((text, mapping), control)
        self.assertNotIn('d8', expansion_counts(checked, 'ordered'))

    def test_grouped_apis_match_strong_shared_controls_and_maps(self):
        entries = ['repeat', 'deep6', 'deep8', 'zero_after', 'ordered', 'boolean']
        auto, shared = prepare(HERE / 'source.vive', entries, calls='auto'), prepare(HERE / 'source.vive', entries, calls='shared')
        self.assertEqual(auto['manifest']['revision'], shared['manifest']['revision'])
        for product, control in zip(auto['manifest']['entries'], shared['manifest']['entries']):
            self.assertEqual(product['api'], control['api'])
            self.assertIn('call_selection', product)
            self.assertNotIn('call_selection', control)
            core = auto['files'][product['core']]
            mappings = json.loads(auto['files'][product['source_map']])['mappings']
            self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mappings))
        explicit = prepare(HERE / 'source.vive', ['repeat'], calls='inline')
        self.assertNotIn('call_selection', explicit['manifest']['entries'][0])

    def test_type_limits_and_other_errors_are_not_fallback_triggers(self):
        checked = Checked(self.source)
        for code, message in [('S_TYPE', 'bad type'), ('S_LIMIT', 'unrelated checked limit')]:
            with self.subTest(code=code), patch.object(Emitter, 'program_export', side_effect=Diagnostic(code, message, Token('', 1, 1))), patch('surface.compiler.shared.emit_shared') as shared:
                with self.assertRaises(Diagnostic) as caught:
                    emit_auto(checked, 'repeat')
                self.assertEqual(caught.exception.code, code)
                self.assertEqual(caught.exception.message, message)
                shared.assert_not_called()
        with patch.object(Emitter, 'program_export', side_effect=OSError('disk failure')), patch('surface.compiler.shared.emit_shared') as shared:
            with self.assertRaises(OSError):
                emit_auto(checked, 'repeat')
            shared.assert_not_called()

    def test_two_budget_failures_retain_both_causes(self):
        checked = Checked(self.source)
        with patch.object(Emitter, 'program_export', side_effect=Diagnostic('S_LIMIT', 'generated slot budget exceeded', Token('', 1, 1))), patch('surface.compiler.shared.emit_shared', side_effect=Diagnostic('S_LIMIT', 'shared emitted program exceeds 8192 lines', Token('', 2, 1))):
            with self.assertRaises(Diagnostic) as caught:
                emit_auto(checked, 'repeat')
            self.assertEqual(caught.exception.code, 'S_LIMIT')
            self.assertIn('inline: generated slot budget exceeded', caught.exception.message)
            self.assertIn('shared: shared emitted program exceeds 8192 lines', caught.exception.message)

    def test_auto_keeps_view_exclusion_and_adopts_copyable_profiles(self):
        sources = [
            'module t; domain N=0..10; record R{x:N;} pub run(x:N)->N{return x;}',
            'module t; domain N=0..10; pub run(view input:Bytes)->N{return N(input.len);}',
            'module t; domain N=0..10; pub run(x:N)->Result[N,N]{return Ok(x);}',
            'module t; domain N=0..10; pub run(x:N)->N{for i in 0..x {} return x;}',
        ]
        for text in sources:
            with self.subTest(source=text), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / 'source.vive'; path.write_text(text)
                checked = load(path)
                # These profiles keep their already-admitted explicit strategies.
                emit_shared(checked, 'run')
                if 'view input:Bytes' in text:
                    with self.assertRaises(Diagnostic) as caught:
                        emit_auto(checked, 'run')
                    self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
                else:
                    # #421 explicitly adopts these initial Source-only refusals;
                    # the frozen #414 packet and its original receipts remain.
                    _, _, decision = emit_auto(checked, 'run')
                    self.assertEqual(decision, dict(selected='inline',
                                                   reason='within-budget', expansions_capped=1))


if __name__ == '__main__':
    unittest.main()
