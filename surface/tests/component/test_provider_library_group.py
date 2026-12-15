"""Exercise generated C headers and captured providers through publication."""
import contextlib
import json
from pathlib import Path
import shutil
from unittest.mock import patch

from surface.tests.component.test_provider_export_groups import FIXTURE
from surface.tools import export_groups, native_library
from surface.tests.component.test_native_library import LibraryCaller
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


class ProviderLibraryGroup(LibraryCaller):
    def setUp(self):
        super().setUp()
        self.client = shutil.copytree(FIXTURE, self.root / FIXTURE.name)
        self.group = shutil.copytree(GROUP, self.root / GROUP.name)
        self.provider = self.client / 'provider/root.vive'

    def test_native_callers_use_the_snapshot_during_generation(self):
        changes = [(self.client / 'source.vive', 'return N(v)?', 'return 0'),
                   (self.provider.parent / 'left.vive', 'return 11', 'return 91')]

        def replace_during(operation):
            def replaced(*args, **kwargs):
                with contextlib.ExitStack() as undo:
                    for path, old, new in changes:
                        source = path.read_text()
                        self.assertIn(old, source)
                        undo.callback(path.write_text, source)
                        path.write_text(source.replace(old, new))
                    return operation(*args, **kwargs)

            return replaced

        orders = json.loads((GROUP / 'CASES.json').read_text())['selection_orders']
        with (patch.object(Selection, 'emit', replace_during(Selection.emit)),
              patch.object(native_library, 'command', replace_during(native_library.command))):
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
        source = self.group / 'source.vive'
        plan = Selection(['run', 'raw'], ['vive_run', 'vive_raw'], True).prepare(source, (self.provider,))
        output = self.root / 'output'
        for path in (source, self.client / 'source.vive',
                     self.provider, self.provider.parent / 'right.vive'):
            with self.subTest(file=path):
                before = path.read_bytes()
                path.write_bytes(before + b'\n')
                with self.assertRaises(export_groups.ExportGroupError) as error:
                    native_library.publish(plan, output, {}, {})
                self.assertEqual(error.exception.code, 'S_STALE')
                self.assertFalse(output.exists())
                path.write_bytes(before)

    def test_a_redirected_provider_already_in_the_graph_is_stale(self):
        source = self.root / 'client.vive'
        source.write_text('import "a.vive"\nimport "b.vive"\n'
                          'pub fn run():word => a.pick()? + b.pick()?\n')
        for name, value in (('a', 11), ('b', 91)):
            (self.root / f'{name}.vive').write_text(f'pub fn pick():word => {value}\n')
        alias = self.root / 'alias.vive'
        alias.symlink_to('a.vive')

        def redirected(*args, **kwargs):
            alias.unlink()
            alias.symlink_to('b.vive')
            try:
                return export_groups.request(*args, **kwargs)
            finally:
                alias.unlink()
                alias.symlink_to('a.vive')

        self.check_result(source, alias, 'run', '', 102)
        with self.assertRaises(export_groups.ExportGroupError) as error:
            export_groups.read_group('native-group', source, ['run'], (alias,),
                                     symbols=['vive_entry'], query=redirected)
        self.assertEqual(error.exception.code, 'S_STALE')

    def test_publication_rechecks_provider_import_targets_even_if_bytes_match(self):
        link = self.provider.parent / 'left.vive'
        first = link.rename(self.root / 'first.vive')
        other = shutil.copyfile(first, self.root / 'second.vive')
        link.symlink_to(first)
        plan = export_groups.prepare(self.client / 'source.vive', ['run'], providers=(self.provider,))
        output = self.root / 'output'
        with self.assertRaises(export_groups.ExportGroupError) as error:
            with export_groups.publication(plan, output, plan['manifest']):
                link.unlink()
                link.symlink_to(other)
        self.assertEqual(error.exception.code, 'S_STALE')
        self.assertFalse(output.exists())

    def test_command_provider_lookup_changes_when_a_local_file_appears(self):
        with patch.object(Path, 'cwd', return_value=self.root):
            graph = export_groups.read_group('api-group', self.client / 'utf8.vive',
                                             ['validate'], ('std/utf8',))['graph']
        self.assertTrue(graph.unchanged())
        (self.root / 'std').mkdir()
        shutil.copyfile(self.provider, self.root / 'std/utf8.vive')
        self.assertFalse(graph.unchanged())

    def test_two_providers_keep_their_private_helpers(self):
        client = self.root / 'client.vive'
        client.write_text('import proc left\nimport proc right\npub fn run():word => left()? + right()?\n')
        folder = self.provider.parent
        self.check_result(client, folder / 'left.vive', 'run', '', 42,
                          extra=['--core-library', str(folder / 'right.vive')])

    def check_result(self, source, provider, entry, arguments, expected, extra=()):
        library = self.build(source, [entry], provider, extra)
        caller = self.root / 'caller.c'
        caller.write_text(f'''#include "vive_entry.h"
int main(void) {{
    struct vive_entry_result r = vive_entry({arguments});
    return !(r.ok && r.out0 == {expected});
}}
''')
        self.consume(library, caller)

    def test_provider_and_client_keep_separate_installed_and_quoted_names(self):
        self.provider.write_text('import std.search\n'
                                 'pub fn bound(data:span, key:word):word => search.upper_bound(data,key)?\n')
        (self.root / 'std').mkdir()
        local = self.root / 'std/search.vive'
        local.write_text('pub fn offset():word => 7\n')
        entry = self.root / 'client.vive'
        entry.write_text('import std.search, std.words\nimport "std/search.vive" as local\n'
                         'import proc bound\n'
                         'pub fn both(data:span, key:word):word\n'
                         '  lo := search.lower_bound(data,key)?\n'
                         '  return lo + bound(data,key)? + local.offset()? + words.total(data)?\n')
        self.check_result(entry, self.provider, 'both', '(const uint64_t[]){1, 3, 3}, 3, 3', 18)

    def test_client_namespace_survives_a_sibling_provider(self):
        folder = self.root / 'maths' / 'numbers'
        folder.mkdir(parents=True)
        root = folder / 'root.vive'
        root.write_text('module maths.numbers.root\nimport maths.numbers.leaf\nimport proc step\n'
                        'pub fn run(x:word):word => step(leaf.pick(x)?)?\n')
        (folder / 'leaf.vive').write_text('module maths.numbers.leaf\npub fn pick(x:word):word => x\n')
        provider = folder / 'step.vive'
        provider.write_text('pub fn step(x:word):word => x + 1\n')
        self.check_result(root, provider, 'run', '21', 22)

    def test_relative_import_keeps_a_siblings_named_dependencies(self):
        folder = self.root / 'util'
        folder.mkdir()
        root = folder / 'root.vive'
        root.write_text('import "leaf.vive"\npub fn flag():bool => leaf.invert(false)?\n')
        (folder / 'leaf.vive').write_text(
            'module util.leaf\nimport util.bits\npub fn invert(x:bool):bool => bits.flip(x)?\n')
        (folder / 'bits.vive').write_text('module util.bits\npub fn flip(x:bool):bool => !x\n')
        entry = self.root / 'client.vive'
        entry.write_text('import proc flag\npub fn run():bool => flag()?\n')
        self.check_result(entry, root, 'run', '', 1)
