"""Opt-in call planning keeps existing admission, controls and publication."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import auto_export, check, Diagnostic, export, load
from surface.tools.export_groups import prepare

HERE = Path(__file__).resolve().parents[1] / 'build/call-planning'


class CallPlanning(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = (HERE / 'source.vive').read_text()

    def test_capped_occurrence_counts_and_both_real_selection_paths(self):
        checked = check(self.source)
        expected = {'repeat': (4, 'inline', 'within-budget'), 'ordered': (4, 'inline', 'within-budget'),
                    'zero_after': (4, 'inline', 'within-budget'), 'boolean': (3, 'inline', 'within-budget'),
                    'deep6': (128, 'shared', 'inline-limit'), 'deep8': (129, 'shared', 'expansion-limit')}
        for entry, (count, selected, reason) in expected.items():
            with self.subTest(entry=entry):
                text, mapping, decision = auto_export(checked, entry)
                self.assertEqual(decision, dict(selected=selected, reason=reason, expansions_capped=count))
                control = export(checked, entry, calls=selected)
                self.assertEqual((text, mapping), control)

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

    def test_source_errors_and_depth_limit_propagate_in_every_mode(self):
        invalid_type = self.source.replace('return twice(x);', 'return true;')
        chain = ['f0(x:N)->N{return x;}']
        chain.extend(f'f{i}(x:N)->N{{return f{i-1}(x);}}' for i in range(1, 14))
        too_deep = ('module depth; domain N=0..10;' + ''.join(chain)
                    + 'pub repeat(x:N)->N{return f13(x);}')
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'bad.vive'
            for source, code in [(invalid_type, 'S_TYPE'), (too_deep, 'S_LIMIT')]:
                path.write_text(source)
                for calls in ('inline', 'shared', 'auto'):
                    with self.subTest(calls=calls, code=code), self.assertRaises(Diagnostic) as caught:
                        prepare(path, ['repeat'], calls=calls)
                    self.assertEqual(caught.exception.code, code)
                    if code == 'S_LIMIT':
                        self.assertIn('depth', caught.exception.message)

    def test_auto_reports_an_output_error_for_the_selected_product(self):
        with tempfile.TemporaryDirectory() as directory:
            destination = Path(directory) / 'missing-parent' / 'unit.vive'
            run = subprocess.run([HERE.parents[3] / 'surface/vive', 'emit-core-export',
                HERE / 'source.vive', '--entry', 'repeat', '--calls', 'auto',
                '--output', destination], capture_output=True, text=True)
            self.assertEqual(run.returncode, 3, run.stderr)
            self.assertEqual(json.loads(run.stderr)['status'], 'tool-error')
            self.assertFalse(destination.exists())

    def test_both_emission_budget_failures_retain_their_causes(self):
        # Each checked addition can refuse, so the emitted frame performs it
        # even if no later expression reads the value.
        locals_ = ''.join(f'x{i}:N := n + {i % 10};\n' for i in range(260))
        program = check('module budget; domain N=0..10; pub run(n:N)->N{'
                        + locals_ + 'return n;}')
        failures = {}
        for calls in ('inline', 'shared', 'auto'):
            with self.subTest(calls=calls):
                with self.assertRaises(Diagnostic) as caught:
                    export(program, 'run', calls=calls)
                self.assertEqual(caught.exception.code, 'S_LIMIT')
                failures[calls] = caught.exception.message
        self.assertEqual(failures['auto'],
                         f"inline: {failures['inline']}; shared: {failures['shared']}")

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
                export(checked, 'run', calls='shared')
                if 'view input:Bytes' in text:
                    with self.assertRaises(Diagnostic) as caught:
                        auto_export(checked, 'run')
                    self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
                else:
                    # #421 explicitly adopts these initial Source-only refusals;
                    # the frozen #414 packet and its original receipts remain.
                    _, _, decision = auto_export(checked, 'run')
                    self.assertEqual(decision, dict(selected='inline',
                                                   reason='within-budget', expansions_capped=1))


if __name__ == '__main__':
    unittest.main()
