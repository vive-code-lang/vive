"""Link policy/publication boundaries; generated ABI and ELF consumers are separate."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from surface.compiler import cli
from surface.tools import native_library, native_library_group, native_link_layout

SOURCE = ('module layout; pub domain N=0..9; '
          'pub run(x:N)->N{return x;} pub other(x:N)->N{return x;}')
COMPACT_FLAGS = ['-Wl,--fatal-warnings', '-Wl,--strip-all', '-Wl,-z,noseparate-code']


class NativeLinkLayout(unittest.TestCase):
    def assert_layout(self, command, opt, *, compact):
        self.assertEqual([flag for flag in command if flag.startswith('-O')], ['-O' + opt])
        self.assertEqual([flag for flag in command if flag in COMPACT_FLAGS],
                         COMPACT_FLAGS if compact else [])

    def build(self, *, grouped=False, layout=None, opt='2', fail=False):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); source = root / 'source.vive'; source.write_text(SOURCE)
            output = root / 'bundle'; commands = []
            args = SimpleNamespace(source=source, output=output, inputs='[]', source_map=None,
                export_name=None, entry=None if grouped else 'run',
                entries=['run', 'other'] if grouped else None,
                core_library=None, calls='inline', opt=opt)
            # Omission exercises callers using the pre-option namespace too.
            if layout is not None: args.link_layout = layout

            def command(argv):
                argv = list(map(str, argv)); commands.append(argv)
                if argv[0] == 'nativeC':
                    exports = Path(argv[3]); exports.mkdir()
                    pairs = argv[4:argv.index('--value-root')]
                    for symbol in pairs[1::2]:
                        (exports / (symbol + '.c')).write_text('/* C fixture */\n')
                        (exports / (symbol + '.h')).write_text('/* header fixture: ' + symbol + ' */\n')
                elif argv[0] == 'fixture-cc':
                    if fail: raise RuntimeError('fixture linker rejects compact flags')
                    Path(argv[-1]).write_bytes(b'linked fixture, not an ELF qualification')

            with patch.dict('os.environ', CC='fixture-cc'), \
                    patch.object(native_library.sys, 'platform', 'linux'), \
                    patch.object(native_library, 'tool', side_effect=lambda name: name), \
                    patch.object(native_library_group, 'tool', side_effect=lambda name: name), \
                    patch.object(native_library, 'command', side_effect=command), \
                    patch.object(native_library_group, 'command', side_effect=command), \
                    redirect_stdout(io.StringIO()):
                if fail:
                    with self.assertRaisesRegex(RuntimeError, 'rejects compact'):
                        native_library.build(args)
                    self.assertFalse(output.exists())
                    return commands
                native_library.build(args)
            files = {p.name: p.read_bytes() for p in output.iterdir()}
            return commands, json.loads(files['manifest.json']), files

    def test_default_bundles_omit_compact_layout_and_preserve_manifest_fields(self):
        for grouped in (False, True):
            with self.subTest(grouped=grouped):
                commands, manifest, _ = self.build(grouped=grouped)
                cc, = [row for row in commands if row[0] == 'fixture-cc']
                self.assert_layout(cc, '2', compact=False)
                common = {'schema_version', 'status', 'format', 'library', 'header', 'calls',
                          'optimization', 'source_revision', 'files', 'transport'}
                self.assertEqual(set(manifest), common | ({'entries'} if grouped else
                                 {'entry', 'symbol', 'api', 'fingerprint'}))
                if grouped:
                    for item in manifest['entries']:
                        self.assertEqual(set(item), {'entry', 'symbol', 'header', 'api', 'fingerprint'})

    def test_compact_both_builders_use_strict_flags_and_separate_policy_metadata(self):
        for grouped in (False, True):
            with self.subTest(grouped=grouped):
                commands, manifest, files = self.build(grouped=grouped, layout='compact')
                cc, = [row for row in commands if row[0] == 'fixture-cc']
                self.assert_layout(cc, '2', compact=True)
                self.assertEqual(manifest['link_layout'], dict(name='compact',
                    transform_flags=['-Wl,--strip-all', '-Wl,-z,noseparate-code'],
                    diagnostic_flags=['-Wl,--fatal-warnings']))
                _, default, old_files = self.build(grouped=grouped)
                self.assertEqual(manifest['fingerprint'] if not grouped else manifest['entries'],
                                 default['fingerprint'] if not grouped else default['entries'])
                for name in files:
                    if name.endswith(('.h', '.json')) and name != 'manifest.json':
                        self.assertEqual(files[name], old_files[name])

    def test_compact_is_independent_of_optimization(self):
        for opt in ('0', 's'):
            commands, manifest, _ = self.build(layout='compact', opt=opt)
            cc, = [row for row in commands if row[0] == 'fixture-cc']
            self.assert_layout(cc, opt, compact=True)
            self.assertEqual(manifest['optimization'], opt)

    def test_linker_failure_never_falls_back_or_publishes_either_bundle(self):
        for grouped in (False, True):
            with self.subTest(grouped=grouped):
                commands = self.build(grouped=grouped, layout='compact', fail=True)
                self.assertEqual(sum(row[0] == 'fixture-cc' for row in commands), 1)

    def test_cli_scopes_layout_to_build_lib_before_source_or_provider_loading(self):
        for command in ('check', 'api', 'core-api', 'run', 'build', 'emit-core-export', 'emit-core-unit'):
            with self.subTest(command=command), redirect_stderr(io.StringIO()) as error:
                self.assertEqual(cli.main([command, '/missing-source', '--link-layout', 'compact']), 3)
                self.assertIn('--link-layout requires build-lib', error.getvalue())

    def test_cli_passes_only_explicit_compact_and_preserves_default_omission(self):
        with patch.object(native_library, 'build', return_value=0) as build:
            for option in ([], ['--link-layout', 'compact']):
                self.assertEqual(cli.main(['build-lib', '/unused-source', '--output', '/unused', *option]), 0)
                self.assertEqual(build.call_args.args[0].link_layout, 'compact' if option else None)
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as caught:
            cli.main(['build-lib', '/unused-source', '--link-layout', 'default'])
        self.assertEqual(caught.exception.code, 2)

    def test_programmatic_unknown_layout_cannot_silently_select_default(self):
        with self.assertRaisesRegex(ValueError, 'unsupported native link layout'):
            self.build(layout='unknown')
        self.assertEqual(native_link_layout.metadata(None), {})


if __name__ == '__main__':
    unittest.main()
