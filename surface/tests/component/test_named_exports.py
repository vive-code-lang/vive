"""Public naming and helper isolation contracts; runtime composition is separate."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import check, export, Provider

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).parents[1]/'named-exports'
CASES = json.loads((HERE/'cases.json').read_text())


class NamedExports(unittest.TestCase):
    def checked(self, provider_name=None):
        library = None
        if provider_name:
            procedure = dict(name=provider_name, formals=[], params=[], orderParams=[], keyParams=[])
            library = Provider(ROOT / 'core/std/owned_vector.vive',
                               dict(nominals=[], procedures=[procedure]))
        return check((HERE / 'left.vive').read_text(), library)

    def test_export_selection_keeps_surface_contracts(self):
        checked = self.checked(); api = checked.api()
        for strategy in ('inline', 'shared'):
            source, mapping = export(checked, 'left', calls=strategy, export_name='chosen')
            self.assertIn('proc chosen in ', source)
            self.assertNotIn('proc surface_export in ', source)
            self.assertEqual(checked.api(), api)
            self.assertTrue(mapping)
            self.assertTrue(all(1 <= item['core_line'] <= len(source.splitlines()) for item in mapping))

    def test_named_helpers_are_private_and_cannot_shadow_the_export(self):
        source, _ = export(self.checked(), 'left', calls='shared', export_name='surface_fn_1')
        self.assertEqual(source.count('proc surface_fn_1 in '), 1)
        self.assertIn('private proc surface_fn_2 in ', source)
        self.assertIn('call surface_fn_2 ', source)
        self.assertNotIn('private proc surface_fn_1 ', source)
        # This exact public entry is a legitimate requested name, not a prefix ban.
        self.assertEqual(sum(line.startswith('proc ') for line in source.splitlines()), 1)

    def test_provider_collision_rejects_both_strategies(self):
        checked = self.checked('occupied')
        for calls in ('inline', 'shared'):
            with self.subTest(calls=calls), self.assertRaisesRegex(
                    RuntimeError, 'collides with a public Core provider'):
                export(checked, 'left', calls=calls, export_name='occupied')

    def test_unused_provider_reserves_public_entry_but_not_private_helpers(self):
        checked = self.checked('surface_fn_1')
        source, _ = export(checked, 'left', calls='shared', export_name='chosen')
        self.assertIn('private proc surface_fn_1 in ', source)
        self.assertNotIn('owned_vector', source)
        with self.assertRaisesRegex(RuntimeError, 'collides with a public Core provider'):
            export(checked, 'left', calls='shared', export_name='surface_fn_1')

    def test_invalid_names_leave_existing_output_and_map_untouched(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)/'unit.vive'; mapping = Path(directory)/'map.json'
            for name in CASES['invalid_names']:
                with self.subTest(name=name):
                    output.write_text('previous source'); mapping.write_text('previous map')
                    run = subprocess.run([ROOT / 'surface/vive', 'emit-core-export',
                        HERE / 'left.vive', '--entry', 'left', '--export-name', name,
                        '--output', output, '--map', mapping], capture_output=True, text=True)
                    self.assertEqual(run.returncode, 3, run.stderr)
                    self.assertIn('ASCII identifier', json.loads(run.stderr)['message'])
                    self.assertEqual(run.stdout, '')
                    self.assertEqual(output.read_text(), 'previous source')
                    self.assertEqual(mapping.read_text(), 'previous map')

    def test_option_rejects_other_commands_before_source_or_tool_work(self):
        for command in ('check', 'api', 'core-api', 'emit-core', 'run', 'build'):
            for flag, value, hint in (('--export-name', 'chosen', 'only by emit-core-export'),
                                      ('--calls', 'shared', 'emit-core-exports')):
                with self.subTest(command=command, flag=flag):
                    run = subprocess.run([ROOT / 'surface/vive', command, '/nonexistent/named.vive',
                                          flag, value], capture_output=True, text=True)
                    self.assertEqual(run.returncode, 3, run.stderr)
                    self.assertIn(hint, json.loads(run.stderr)['message'])
                    self.assertEqual(run.stdout, '')


if __name__ == '__main__': unittest.main()
