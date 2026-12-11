"""Public native groups preserve complete admission and exact entry contracts."""
from pathlib import Path
from types import SimpleNamespace
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import Diagnostic
from surface.tools import cli
from surface.tools import export_groups, native_library
from surface.tools.native_library_group import Selection
from surface.tools.native_frontend import request

HERE = Path(__file__).resolve().parents[1] / 'build/library-group'


def args(**changes):
    values = dict(source=HERE / 'plain.vive', entries=['increase', 'flip', 'choose', 'at'],
                  entry=None, export_name=None, core_library=None, calls='inline')
    values.update(changes)
    return SimpleNamespace(**values)


def prepare(options):
    selection = Selection.from_args(options)
    return selection.prepare(options.source, options.calls), selection.symbols


class NativeLibraryGroup(unittest.TestCase):
    def test_mixed_entries_keep_each_public_contract_and_selection_order(self):
        for calls in ('inline', 'shared'):
            plan, symbols = prepare(args(calls=calls))
            self.assertEqual(symbols, ['vive_increase', 'vive_flip', 'vive_choose', 'vive_at'])
            entries = plan['manifest']['entries']
            self.assertEqual([entry['core_entry'] for entry in entries],
                             ['bundle_entry_' + str(i) for i in range(4)])
            self.assertEqual(entries[0]['api']['domains']['N'], [0, 20])
            self.assertNotEqual(entries[0]['api'], entries[1]['api'])
            self.assertEqual(len(plan['files']['exports.vive'].splitlines()), 4)
            export_groups.fresh(plan)

    def test_single_frame_imports_resolve_from_the_build_directory(self):
        path = HERE.parents[3] / 'core/tests/integration/tooling/entry.vive'
        options = args(source=path, entries=None, entry='compute')
        with tempfile.TemporaryDirectory() as directory:
            stage = Path(directory)
            _, plan, _, _ = native_library.prepare(options, stage, Selection.from_args(options))
            entry, = plan['manifest']['entries']
            run = request('run', path=stage / entry['core'], source=plan['files'][entry['core']],
                          entry=entry['core_entry'], inputs=[5])
            self.assertEqual(run['observation']['result'], 12)

    def test_invalid_unknown_private_and_excess_selections_never_reach_tools(self):
        for selection in ([], ['increase'] * 2, ['increase', '../at'],
                          ['increase', 'missing'], ['increase', 'hidden'],
                          [f'name{i}' for i in range(9)]):
            with self.subTest(selection=selection), tempfile.TemporaryDirectory() as directory, \
                    patch.object(native_library.sys, 'platform', 'linux'), \
                    patch.object(native_library, 'command') as command:
                with self.assertRaises((export_groups.ExportGroupError, Diagnostic)):
                    native_library.build(args(entries=selection, inputs='[]', source_map=None,
                                              output=Path(directory) / 'bundle'))
                command.assert_not_called()

    def test_case_colliding_headers_are_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'case.vive'
            source.write_text('module case; domain N=0..1; '
                              'pub read(n:N)->N{return n;} pub Read(n:N)->N{return n;}')
            with self.assertRaisesRegex(export_groups.ExportGroupError, 'ignoring case'):
                prepare(args(source=source, entries=['read', 'Read']))

    def test_group_selection_does_not_expose_dependency_private_helper(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'values.vive').write_text((HERE / 'modules/values.vive').read_text())
            source = root / 'entry.vive'
            source.write_text((HERE / 'modules/entry.vive').read_text()
                              + 'pub leak(n:v.N)->v.R{return v.helper(n);}')
            with self.assertRaises(Diagnostic):
                prepare(args(source=source, entries=['square', 'advance']))

    def test_group_flag_conflicts(self):
        for change in (dict(entry='increase'), dict(export_name='vive_custom')):
            with self.subTest(change=change), self.assertRaises(ValueError):
                prepare(args(**change))

    def test_group_flag_rejected_on_other_commands(self):
        for name in ('check', 'api', 'core-api', 'run', 'emit-core-export'):
            with self.subTest(command=name):
                run = subprocess.run([HERE.parents[3] / 'surface/vive', name, HERE / 'plain.vive',
                                      '--entries', 'increase'], capture_output=True, text=True)
                self.assertEqual(run.returncode, 3, run.stderr)
                self.assertIn('--entries requires build-lib', run.stderr)

    def test_existing_single_entry_dispatch_is_unchanged(self):
        with patch.object(native_library, 'build', return_value=0) as build:
            self.assertEqual(cli.main(['build-lib', str(HERE / 'plain.vive'),
                                       '--entry', 'increase', '--output', '/uncreated']), 0)
            self.assertIsNone(build.call_args.args[0].entries)
            self.assertEqual(build.call_args.args[0].entry, 'increase')


if __name__ == '__main__':
    unittest.main()
