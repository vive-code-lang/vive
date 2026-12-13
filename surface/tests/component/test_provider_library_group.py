"""Exercise generated C headers and provider relocation before publication."""
import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from surface.tests.component.test_provider_export_groups import FIXTURE
from surface.tools import export_groups, native_library, provider_stage
from surface.tools.cli import main
from surface.tools.native_library_group import Selection

GROUP = FIXTURE.parent / 'library-provider-group'
UTF8 = FIXTURE.parents[1] / 'libraries/utf8/CASES.json'


def utf8_consumer(entry, symbol, rows):
    lines = [f'#include "{symbol}.h"', '#include <assert.h>', '#include <string.h>', 'int main(void) {']
    for row in rows:
        data = bytes.fromhex(row['data'])
        backing = ','.join(map(str, [165, *data, 90]))
        inputs = ','.join(map(str, [len(data), *row.get('inputs', [])]))
        words = row['words']
        if entry == 'valid':
            words = [int(words[0] == 0)]
        lines += [f'#line 1 "{entry}/{row["id"]}"', '{',
                  f'uint8_t bytes[]={{{backing}}}, original[sizeof bytes];',
                  'memcpy(original,bytes,sizeof bytes);',
                  f'struct {symbol}_result r = {symbol}(bytes+1,{inputs});',
                  f'assert(r.ok=={int(words is not None)});',
                  'assert(memcmp(original,bytes,sizeof bytes)==0);']
        lines += [f'assert(r.out_v{i}=={word});' for i, word in enumerate(words or [])]
        lines.append('}')
    return '\n'.join([*lines, '}'])


class ProviderLibraryGroup(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.client = shutil.copytree(FIXTURE, self.root / FIXTURE.name)
        self.group = shutil.copytree(GROUP, self.root / GROUP.name)
        self.provider = self.client / 'provider/root.vive'
        self.options = SimpleNamespace(source=self.group / 'source.vive', core_library=self.provider,
                                       entries=['run', 'raw'], entry=None, export_name=None,
                                       core_query=None, lake=None)

    def prepare(self):
        return native_library.prepare(self.options, self.root, Selection.from_args(self.options))

    def build(self, source, entries, provider=None):
        output = self.root / ('lib-' + '-'.join(entries))
        args = ['build-lib', str(source), '--entries' if len(entries) > 1 else '--entry',
                *entries, '--output', str(output)]
        if provider:
            args += ['--core-library', str(provider)]
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(main(args), 0)
        if len(entries) > 1:
            manifest = json.loads((output / 'manifest.json').read_text())
            self.assertEqual([row['entry'] for row in manifest['entries']], entries)
        return output

    def consume(self, library, source):
        executable = self.root / 'consumer'
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-I', library, source,
                        library / 'libvive.so', '-o', executable], check=True)
        subprocess.run([executable], check=True)

    def test_native_callers_use_the_snapshot_during_generation(self):
        changes = [(self.client / 'source.vive', 'return N(v)?', 'return 0'),
                   (self.provider.parent / 'left.vive', 'return 11', 'return 91')]
        original_command = native_library.command

        def replace_during_command(*args, **kwargs):
            with contextlib.ExitStack() as undo:
                for path, old, new in changes:
                    source = path.read_text()
                    self.assertIn(old, source)
                    undo.callback(path.write_text, source)
                    path.write_text(source.replace(old, new))
                return original_command(*args, **kwargs)

        orders = json.loads((GROUP / 'CASES.json').read_text())['selection_orders']
        with patch.object(native_library, 'command', side_effect=replace_during_command):
            for entries in [['run'], *orders]:
                fixture = self.client if len(entries) == 1 else self.group
                output = self.build(fixture / 'source.vive', entries, self.provider)
                self.consume(output, fixture / 'consumer.c')

    def test_original_utf8_cases_and_byte_equality(self):
        cases = json.loads(UTF8.read_text())
        entries = ['validate', 'window', 'valid']
        grouped = self.build(self.client / 'utf8.vive', entries)
        self.consume(grouped, GROUP / 'utf8.c')
        caller = self.root / 'utf8.c'
        for entry in entries:
            single = self.build(self.client / 'utf8.vive', [entry])
            rows = cases['windows' if entry == 'window' else 'validation']
            for library, symbol in ((single, 'vive_entry'), (grouped, 'vive_' + entry)):
                caller.write_text(utf8_consumer(entry, symbol, rows))
                self.consume(library, caller)
        self.consume(self.build(self.group / 'bundled.vive', ['valid', 'equal']), GROUP / 'bundled.c')

    def test_each_source_and_private_provider_is_rechecked_before_publication(self):
        plan, _, _, recheck = self.prepare()
        output = self.root / 'output'
        for path in (self.options.source, self.client / 'source.vive',
                     self.provider, self.provider.parent / 'right.vive'):
            with self.subTest(file=path):
                before = path.read_bytes()
                path.write_bytes(before + b'\n')
                with self.assertRaises(export_groups.ExportGroupError) as error:
                    native_library.publish(plan, output, {}, {}, freshness=recheck)
                self.assertEqual(error.exception.code, 'S_STALE')
                self.assertFalse(output.exists())
                path.write_bytes(before)

    def test_relocation_must_preserve_the_second_contract(self):
        stage_provider = provider_stage.stage_provider

        def change_second(*args, **kwargs):
            staged = stage_provider(*args, **kwargs)
            root = staged.mapping[str(self.options.source)]
            root.write_text(root.read_text().replace('v0:word', 'v0:u8'))
            return staged

        with patch.object(provider_stage, 'stage_provider', side_effect=change_second):
            with self.assertRaisesRegex(ValueError, 'public source contract'):
                self.prepare()

    def test_command_provider_lookup_changes_when_a_local_file_appears(self):
        with patch.object(Path, 'cwd', return_value=self.root):
            graph = export_groups.ExportSource(self.client / 'utf8.vive', ('std/utf8',))
        self.assertTrue(graph.unchanged())
        (self.root / 'std').mkdir()
        shutil.copyfile(self.provider, self.root / 'std/utf8.vive')
        self.assertFalse(graph.unchanged())
