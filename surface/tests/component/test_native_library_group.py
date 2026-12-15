"""Compile the independent Linux C callers against single and grouped exports."""
import ctypes
import json
from pathlib import Path
import subprocess
from types import SimpleNamespace
from unittest.mock import patch

from surface.tests.component.test_native_library import LibraryCaller
from surface.tools import export_groups, native_library
from surface.tools.native_frontend import Diagnostic, request
from surface.tools.native_library_group import Selection

HERE = Path(__file__).resolve().parents[1] / 'build/library-group'
SINGLE = HERE.parent / 'library'


def options(**changes):
    values = dict(source=HERE / 'plain.vive', entries=['increase', 'flip'], entry=None,
                  export_name=None, core_library=None, inputs='[]', source_map=None)
    return SimpleNamespace(**(values | changes))


class NativeLibraryGroup(LibraryCaller):
    def test_independent_single_callers(self):
        for name in json.loads((SINGLE / 'CASES.json').read_text())['positive']:
            with self.subTest(name=name):
                library = self.build(SINGLE / (name + '.vive'), ['run'])
                self.consume(library, SINGLE / (name + '.c'))

    def test_floating_point_group(self):
        source = HERE.parents[3] / 'core/tests/integration/typed_lanes/maps.vive'
        library = self.build(source, ['wide_fma', 'wide_root'])
        self.consume(library, HERE / 'math.c')

    def test_saved_word_across_calls(self):
        source = HERE.parents[3] / 'core/tests/integration/linked_calls/banks.vive'
        library = self.build(source, ['main'])
        self.consume(library, HERE / 'saved.c')
        self.assertFalse(hasattr(ctypes.CDLL(str(library / 'libvive.so')), 'vv_rt_save'))

    def test_shared_success_and_refusal_field(self):
        source = HERE.parents[3] / 'core/tests/integration/source_forms/frame_places.vive'
        self.consume(self.build(source, ['split']), HERE / 'split.c')

    def test_local_record_in_grouped_c_headers(self):
        source = HERE.parents[3] / 'core/tests/integration/objects/packets.vive'
        library = self.build(source, ['make', 'sample'])
        self.consume(library, HERE / 'packet.c')

    def test_roots_share_a_host_view(self):
        source = HERE.parents[3] / 'core/tests/integration/checked_optimizer/hosts.vive'
        library = self.build(source, ['guarded', 'dynamic'])
        self.consume(library, HERE / 'host.c')

    def test_host_exports_named_after_runtime_headers(self):
        source = HERE.parents[3] / 'core/tests/integration/checked_optimizer/hosts.vive'
        for entry, symbol in [('guarded', 'vive_abi'), ('dynamic', 'vive_views')]:
            with self.subTest(symbol=symbol):
                self.build(source, [entry], extra=['--export-name', symbol])

    def test_standard_result_crosses_project_directories(self):
        source = HERE / 'result.vive'
        target = self.root / 'result.vive'
        target.write_bytes(source.read_bytes())
        maker = self.build(source, ['create'], extra=['--export-name', 'vive_create'])
        reader = self.build(target, ['read'], extra=['--export-name', 'vive_read'])
        self.consume(maker, HERE / 'result.c', ['-I', reader, '-Werror=incompatible-pointer-types'],
                     links=[reader / 'libvive.so'])

    def test_custom_symbol_and_header(self):
        (self.root / 'scalar.vive').write_bytes((SINGLE / 'scalar.vive').read_bytes())
        source = self.root / 'entry.vive'
        source.write_text('pub import "scalar.vive" (run as `next-value`)\n')
        library = self.build(source, ['next-value'], extra=['--export-name', 'vive_citrus'])
        self.consume(library, SINGLE / 'scalar.c',
                     ['-DVIVE_HEADER="vive_citrus.h"', '-DVIVE_FN=vive_citrus',
                      '-DVIVE_RESULT=vive_citrus_result'])

    def test_mixed_and_reexported_roots_in_both_orders(self):
        cases = json.loads((HERE / 'CASES.json').read_text())
        for name, source, caller in [('plain', 'plain.vive', 'plain.c'),
                                     ('modules', 'modules/entry.vive', 'modules/consumer.c')]:
            entries = cases[name]['entries']
            for order, opt in [(entries, '2'), (entries[::-1], 's')]:
                with self.subTest(order=order):
                    library = self.build(HERE / source, order, extra=['--opt', opt])
                    self.consume(library, HERE / caller)

    def test_single_frame_imports(self):
        source = HERE.parents[3] / 'core/tests/integration/tooling/entry.vive'
        library = self.build(source, ['compute'])
        caller = self.root / 'caller.c'
        caller.write_text('#include "vive_entry.h"\n'
                          'int main(void) { struct vive_entry_result r = vive_entry(5);'
                          'return !(r.ok && r.out_output == 12); }\n')
        self.consume(library, caller)

    def test_import_retargeted_only_during_native_rendering(self):
        source = self.root / 'entry.vive'
        source.write_text('pub import "alias.vive" (read)\n')
        alias = self.root / 'alias.vive'
        (self.root / 'a.vive').write_text('pub fn read():word => 11\n')
        (self.root / 'b.vive').write_text('pub fn read():word => 91\n')
        alias.symlink_to('a.vive')

        def redirected(*args, **kwargs):
            alias.unlink()
            alias.symlink_to('b.vive')
            try:
                return request(*args, **kwargs)
            finally:
                alias.unlink()
                alias.symlink_to('a.vive')

        selection = Selection.from_args(options(entries=['read']))
        with self.assertRaises(export_groups.ExportGroupError) as error:
            selection.prepare(source, query=redirected)
        self.assertEqual(error.exception.code, 'S_STALE')

    def test_name_collisions_and_inaccessible_roots_never_reach_tools(self):
        invalid = [[], ['increase'] * 2, ['increase', '../at'], ['increase', 'missing'],
                   ['increase', 'hidden']]
        for names in invalid:
            with self.subTest(names=names), patch.object(native_library, 'command') as command:
                with self.assertRaises((export_groups.ExportGroupError, Diagnostic)):
                    native_library.build(options(entries=names, output=self.root / 'bundle'))
                command.assert_not_called()

    def test_case_colliding_headers_are_refused(self):
        source = self.root / 'case.vive'
        source.write_text('pub fn read():word => 1\npub fn Read():word => 2\n')
        with self.assertRaisesRegex(export_groups.ExportGroupError, 'ignoring case'):
            native_library.build(options(source=source, entries=['read', 'Read'], output=self.root / 'bundle'))

    def test_unselected_worker_cannot_call_a_private_import(self):
        (self.root / 'values.vive').write_bytes((HERE / 'modules/values.vive').read_bytes())
        source = self.root / 'entry.vive'
        source.write_text((HERE / 'modules/entry.vive').read_text() +
                          'fn leak(n:N):R => values.helper(n)?\n')
        with self.assertRaises(Diagnostic):
            export_groups.prepare(source, ['square', 'advance'])

    def test_single_and_grouped_selections_cannot_be_combined(self):
        for change in (dict(entry='increase'), dict(export_name='vive_custom')):
            with self.subTest(change=change), self.assertRaises(ValueError):
                Selection.from_args(options(**change))

    def test_group_flag_rejected_on_other_commands(self):
        for name in ('check', 'api', 'run', 'emit-core-export'):
            with self.subTest(command=name):
                run = subprocess.run([HERE.parents[3] / 'vive', name, HERE / 'plain.vive',
                                      '--entries', 'increase'], capture_output=True, text=True)
                self.assertNotEqual(run.returncode, 0)
