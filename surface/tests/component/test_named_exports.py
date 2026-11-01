"""Public naming and helper isolation contracts; runtime composition is separate."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.cli import main
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked, Emitter
from surface.compiler.shared import emit_shared

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).parents[1]/'named-exports'
CASES = json.loads((HERE/'cases.json').read_text())


class NamedExports(unittest.TestCase):
    def checked(self, library=None):
        return Checked((HERE/'left.vive').read_text(), library)

    def test_export_selection_keeps_surface_contracts(self):
        checked = self.checked(); api = checked.api()
        for strategy in ('inline', 'shared'):
            source, mapping = (Emitter(checked).program_export('left', export_name='chosen') if strategy=='inline'
                               else emit_shared(checked, 'left', export_name='chosen'))
            self.assertIn('proc chosen in ', source)
            self.assertNotIn('proc surface_export in ', source)
            self.assertEqual(checked.api(), api)
            self.assertTrue(mapping)
            self.assertTrue(all(1 <= item['core_line'] <= len(source.splitlines()) for item in mapping))

    def test_named_helpers_are_private_and_cannot_shadow_the_export(self):
        source, _ = emit_shared(self.checked(), 'left', export_name='surface_fn_1')
        self.assertEqual(source.count('proc surface_fn_1 in '), 1)
        self.assertIn('private proc surface_fn_2 in ', source)
        self.assertIn('call surface_fn_2 ', source)
        self.assertNotIn('private proc surface_fn_1 ', source)
        # This exact public entry is a legitimate requested name, not a prefix ban.
        self.assertEqual(sum(line.startswith('proc ') for line in source.splitlines()), 1)

    def test_provider_collision_rejects_both_strategies(self):
        library = CoreLibrary(ROOT/'core/std/owned_vector.vive',
                              dict(nominals=[], procedures=[dict(name='occupied')]))
        checked = self.checked(library)
        for emit in (lambda: Emitter(checked).program_export('left', export_name='occupied'),
                     lambda: emit_shared(checked, 'left', export_name='occupied')):
            with self.assertRaisesRegex(ValueError, 'collides with a public Core provider'):
                emit()

    def test_unused_provider_reserves_public_entry_but_not_private_helpers(self):
        library = CoreLibrary(ROOT/'core/std/owned_vector.vive',
                              dict(nominals=[], procedures=[dict(name='surface_fn_1')]))
        checked = self.checked(library)
        source, _ = emit_shared(checked, 'left', export_name='chosen')
        self.assertIn('private proc surface_fn_1 in ', source)
        self.assertNotIn('owned_vector', source)
        with self.assertRaisesRegex(ValueError, 'collides with a public Core provider'):
            emit_shared(checked, 'left', export_name='surface_fn_1')

    def test_invalid_names_leave_existing_output_and_map_untouched(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)/'unit.vive'; mapping = Path(directory)/'map.json'
            for name in CASES['invalid_names']:
                with self.subTest(name=name):
                    output.write_text('previous source'); mapping.write_text('previous map')
                    stdout, stderr = io.StringIO(), io.StringIO()
                    with redirect_stdout(stdout), redirect_stderr(stderr):
                        code = main(['emit-core-export', str(HERE/'left.vive'), '--entry', 'left',
                                     '--export-name', name, '--output', str(output), '--map', str(mapping)])
                    self.assertEqual(code, 3)
                    self.assertIn('ASCII identifier', json.loads(stderr.getvalue())['message'])
                    self.assertEqual(stdout.getvalue(), '')
                    self.assertEqual(output.read_text(), 'previous source')
                    self.assertEqual(mapping.read_text(), 'previous map')

    def test_option_rejects_other_commands_before_source_or_tool_work(self):
        for command in ('check', 'api', 'core-api', 'emit-core', 'run', 'build'):
            with self.subTest(command=command):
                stdout, stderr = io.StringIO(), io.StringIO()
                with redirect_stdout(stdout), redirect_stderr(stderr):
                    code = main([command, '/nonexistent/named.vive', '--export-name', 'chosen'])
                self.assertEqual(code, 3)
                self.assertIn('only by emit-core-export', json.loads(stderr.getvalue())['message'])
                self.assertEqual(stdout.getvalue(), '')


if __name__ == '__main__': unittest.main()
