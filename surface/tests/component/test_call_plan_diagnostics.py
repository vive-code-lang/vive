"""Budget recovery is advice; original refusals and publication stay intact."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, auto_export, check, export, load

ROOT = Path(__file__).resolve().parents[3]
FIXTURE = ROOT / 'surface/tests/build/call-planning/source.vive'


class CallPlanDiagnostics(unittest.TestCase):
    def test_inline_expansion_advice_preserves_the_original_diagnostic(self):
        program = load(FIXTURE)
        with self.assertRaises(Diagnostic) as caught:
            export(program, 'deep8')
        record = caught.exception.record()
        self.assertEqual((record['code'], record['message']),
                         ('S_LIMIT', 'call expansion budget exceeded'))
        details = record['details']
        self.assertEqual({k: details[k] for k in
                          ('kind', 'requested', 'budget', 'limit', 'action', 'calls')},
                         dict(kind='call-plan-limit', requested='inline',
                              budget='call-expansions', limit=128,
                              action='try-shared', calls='shared'))
        self.assertIn('success is not guaranteed', details['hint'])
        # The next request must explicitly opt in. The original request never
        # silently emits a shared product or changes the process default.
        shared, mapping = export(program, 'deep8', calls='shared')
        self.assertTrue(shared.startswith('proc '))
        self.assertTrue(mapping)
        self.assertEqual(auto_export(program, 'deep8')[:2], (shared, mapping))
        with self.assertRaises(Diagnostic):
            export(program, 'deep8')

    def test_cli_refusal_publishes_neither_core_nor_source_map(self):
        with tempfile.TemporaryDirectory() as directory:
            for flags in ([], ['--calls', 'inline']):
                with self.subTest(flags=flags):
                    output = Path(directory) / 'unit.vive'
                    source_map = Path(directory) / 'unit.map.json'
                    result = subprocess.run([ROOT / 'surface/vive', 'emit-core-export',
                        FIXTURE, '--entry', 'deep8', '--output', output,
                        '--map', source_map, *flags], capture_output=True, text=True)
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertEqual(result.stdout, '')
                    record = json.loads(result.stderr)
                    self.assertEqual(record['status'], 'rejected')
                    self.assertEqual(record['diagnostic']['details']['action'], 'try-shared')
                    self.assertFalse(output.exists())
                    self.assertFalse(source_map.exists())

    def test_shared_advice_does_not_promise_a_single_large_frame_will_fit(self):
        # Independent checked additions cannot be erased merely because the
        # final return ignores them. Sharing cannot shrink this one large frame.
        locals_ = ''.join(f'x{i}:N := n + {i % 10};' for i in range(260))
        program = check('module budget; domain N=0..10; pub run(n:N)->N{'
                        + locals_ + 'return n;}')
        for mode in ('inline', 'shared', 'auto'):
            with self.subTest(mode=mode), self.assertRaises(Diagnostic) as caught:
                export(program, 'run', calls=mode)
            record = caught.exception.record()
            self.assertEqual(record['code'], 'S_LIMIT')
            if mode == 'inline':
                self.assertEqual(record['details']['budget'], 'frame-slots')
                self.assertEqual(record['details']['limit'], 256)
            else:
                self.assertNotIn('details', record)

    def test_type_and_auto_profile_errors_do_not_suggest_a_budget_retry(self):
        with self.assertRaises(Diagnostic) as caught:
            check('module t; domain N=0..10; pub run(x:N)->N{return true;}')
        self.assertEqual(caught.exception.code, 'S_TYPE')
        self.assertNotIn('details', caught.exception.record())
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'source.vive'
            path.write_text('module t; domain N=0..10; '
                            'pub run(view input:Bytes)->N{return N(input.len);}')
            program = load(path)
            with self.assertRaises(Diagnostic) as caught:
                auto_export(program, 'run')
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
            details = caught.exception.record()['details']
            self.assertEqual(details['kind'], 'call-plan-profile')
            self.assertEqual(details['excluded'], ['non-copyable-parameter'])
            self.assertEqual(details['action'], 'select-explicit')
            self.assertEqual(details['strategies'], ['inline', 'shared'])

    def test_unused_view_helper_still_excludes_the_whole_program(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'source.vive'
            path.write_text('module t; domain N=0..10; '
                            'unused(view input:Bytes)->N{return N(input.len);} '
                            'pub run(n:N)->N{return n;}')
            program = load(path)
            # Selecting a scalar-only root must not silently turn a whole-graph
            # policy into a reachable-only policy.
            for mode in ('inline', 'shared'):
                self.assertTrue(export(program, 'run', calls=mode)[0])
            with self.assertRaises(Diagnostic) as caught:
                auto_export(program, 'run')
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
            self.assertEqual(caught.exception.message,
                             'automatic call planning requires a pure copyable Source graph')
            self.assertEqual(caught.exception.record()['details']['excluded'],
                             ['non-copyable-parameter'])


    def test_resource_provider_reasons_do_not_widen_automatic_admission(self):
        from surface.tests.component.test_consuming_variant_source import HERE, interface
        from surface.tests.native import Provider
        program = check((HERE/'source.vive').read_text(),
                        Provider.for_source(HERE.parent/'provider.vive', interface()))
        self.assertTrue(export(program, 'run', calls='shared')[0])
        with self.assertRaises(Diagnostic) as caught:
            auto_export(program, 'run')
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
        details = caught.exception.record()['details']
        self.assertEqual(details['action'], 'select-explicit')
        self.assertTrue({'provider', 'resources', 'external-body'} <= set(details['excluded']))
        self.assertNotEqual(details['action'], 'try-shared')


if __name__ == '__main__':
    unittest.main()
