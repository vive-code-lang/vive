"""Public names, module visibility and forwarding across generated frames."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import check, export, Provider
from surface.tools.native_frontend import Diagnostic, request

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

    def test_frame_aliases_respect_imported_visibility(self):
        frame = "in val x:word r?:word ok r err -\n"
        source = f"import dep.vive\nproc go {frame}  tail bundle_entry_0 x r\nend\n"
        dep = (f"proc bundle_entry_0 {frame}  tail dep-only x r\nend\n"
               f"private proc dep-only {frame}  move x r\n  return ok\nend\n")
        with tempfile.TemporaryDirectory() as directory:
            scope = dict(path=Path(directory)/'app.vive', outputDir=directory, files={'dep.vive': dep})

            def emit(name):
                return request('emit-core-export', entry='go', exportName=name, source=source, **scope)

            with self.assertRaisesRegex(RuntimeError, '--export-name'):
                emit('bad.name')
            with self.assertRaisesRegex(Diagnostic, 'S_DUPLICATE'):
                emit('bundle_entry_0')
            with self.assertRaisesRegex(Diagnostic, 'S_DUPLICATE'):
                request('export-group', entries=['go'], bundle=True, source=source, **scope)
            result = request('run', entry='dep-only', inputs=[7], source=emit('dep-only')['core'], **scope)
            self.assertEqual(result['observation']['result'], 7)

    def test_frame_groups_replay_in_the_working_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'steps #1.vive'
            path.write_text('fn plus(edit x:word) -> :word = x +% 1\n'
                            'fn twice(x:word) -> :word = x *% 2\n')
            for bundle in (True, False):
                rows = request('export-group', path=path, entries=['twice', 'plus'], bundle=bundle)['entries']
                for row, expected in zip(rows, (14, 8), strict=True):
                    self.assertEqual(row['api'], request('api', path=path, entry=row['entry']))
                    run = request('run', path='entry.vive', source=row['core'], entry=row['core_entry'], inputs=[7])
                    self.assertEqual(run['observation']['result'], expected)

    def test_generic_alias_keeps_bounds_on_the_header_only(self):
        source = 'proc pass<K:key> in val x:word r?:word ok r err -\n  move x r\n  return ok\nend\n'
        entry = dict(path='app.vive', source=source, entry='pass<K:key>')
        unit = request('emit-core-export', exportName='keep', **entry)
        self.assertEqual(unit['core_entry'], 'keep<K:key>')
        caller = 'proc go in val x:word r?:word ok r err -\n  tail keep<word> x r\nend\n'
        run = request('run', path='app.vive', source=unit['core'] + caller, entry='go', inputs=[25])
        self.assertEqual(run['observation']['result'], 25)
        with self.assertRaisesRegex(Diagnostic, 'concrete entry'):
            request('emit-core', inputs=[25], **entry)

    def test_bound_frame_keeps_generic_main_under_a_fresh_name(self):
        source = ('import dep.vive\nprivate proc main<T> in val x:T r?:T ok r err -\n'
                  '  move x r\n  return ok\nend\n'
                  'proc go in val x:word r?:word ok r err -\n  tail main<word> x r\nend\n')
        dep = 'proc _frame_main in x:word ok x err x\n  return ok\nend\n'
        with tempfile.TemporaryDirectory() as directory:
            scope = dict(path=Path(directory)/'app.vive', outputDir=directory, files={'dep.vive': dep})
            unit = request('emit-core', entry='go', inputs=[8], source=source, **scope)
            run = request('run', entry='main', inputs=[], source=unit['core'], **scope)
            self.assertEqual(run['observation']['result'], 8)
            scope['files']['dep.vive'] = dep.replace('_frame_main', 'main')
            with self.assertRaisesRegex(RuntimeError, "provider's 'main'"):
                request('emit-core', entry='go', inputs=[8], source=source, **scope)

    def test_group_retains_each_entry_of_a_named_interface_module(self):
        with tempfile.TemporaryDirectory() as directory:
            path = ROOT / 'core/tests/integration/callable/generic.vive'
            generic, concrete = request('export-group', path=path, outputDir=directory,
                                        entries=['round_trip<T>', 'exercise'])['entries']
            target = Path(directory) / 'unit.vive'
            request('check', path=target, source=generic['core'])
            run = request('run', path=target, source=concrete['core'], entry='exercise', inputs=[12])
            self.assertEqual(run['observation']['result'], 12)

    def test_peer_access_stays_with_the_original_file(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory) / 'source files'
            base.mkdir()
            (base / 'owner.vive').write_text('private adjust open in peer.vive x:word -> y:word = x +% 1\n')
            peer = base / 'peer.vive'
            peer.write_text('imports owner\nfn bridge(n:word) -> result:word = adjust(n)?\n')
            unit = request('emit-core-export', path=peer, entry='bridge', exportName='visit', outputDir=directory)
            target = Path(directory) / 'unit.vive'
            run = request('run', path=target, source=unit['core'], entry='visit', inputs=[8])
            self.assertEqual(run['observation']['result'], 9)
            with self.assertRaisesRegex(Diagnostic, "adjust.*private"):
                request('check', path=target, source=unit['core'].replace('tail bridge', 'tail adjust'))

    def test_export_keeps_interface_bindings_and_private_captures(self):
        examples = ROOT / 'core/tests/integration/callable'
        with tempfile.TemporaryDirectory() as directory:
            for file, entry, alias, expected in [('generic', 'exercise', 'exercise', 12),
                                                 ('private', 'capture', 'collect', 42)]:
                with self.subTest(file=file):
                    unit = request('emit-core-export', path=examples / (file + '.vive'),
                                   entry=entry, exportName=alias, outputDir=directory)
                    run = request('run', path=Path(directory) / 'unit.vive', source=unit['core'],
                                  entry=alias, inputs=[12])
                    self.assertEqual(run['observation']['result'], expected)

    def test_fixed_inputs_use_the_resolved_word_layout(self):
        source = ('pub proc difference in left:word r right:word ok left r:word right err left right !{spawn}\n'
                  '  sub r right left\n  return ok\nend\n')
        unit = request('emit-core', path='math.vive', source=source, entry='difference', inputs=[3, 15])
        run = request('run', path='bound.vive', source=unit['core'], entry='main', inputs=[])
        self.assertEqual(run['observation']['result'], 12)
        branded = ('frame Token x:word y:word\n  state args x\n  state done y\nend\n'
                   'pub proc f in %Token.args ok %Token.done err %Token.args\n  move x y\n  return ok\nend\n')
        with self.assertRaisesRegex(Diagnostic, 'S_UNSUPPORTED'):
            request('emit-core', path='state.vive', source=branded, entry='f', inputs=[3])

    def test_protocol_main_still_requires_its_live_input(self):
        source = ('import channel\nproc main in val x:word out?:word @tx ok x out err x out\n'
                  '  set out x\n  channel.close-tx\n  return ok\nend\n')
        with self.assertRaisesRegex(Diagnostic, 'S_INPUT'):
            request('emit-core', path='input.vive', source=source, entry='main', inputs=[])

    def test_generated_callers_keep_protocol_grants_and_refusal_results(self):
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory) / 'generated.vive'
            group = request('export-group', path=ROOT / 'core/examples/service.vive',
                            entries=['sender', 'receiver'], bundle=True, outputDir=directory)
            for item in group['entries']:
                request('check', path=target, source=item['core'])
            unit = request('emit-core', path=ROOT / 'core/tests/integration/linked_calls/service.vive',
                           entry='main', inputs=[], outputDir=directory)
            target.write_text(unit['core'])
            result = json.loads(subprocess.check_output([ROOT / 'vive', 'run', target]))
            self.assertEqual(result['channel']['received'], [8])
            self.assertEqual(result['rows'][0]['word'], 8)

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
