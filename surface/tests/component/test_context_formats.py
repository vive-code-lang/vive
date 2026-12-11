"""Checked-source replies preserve full snapshots, validation and boundaries."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.native import export, load, request
from surface.tools import context, edit
from surface.tools.core_interface import ProviderSource
from surface.tests.fixtures.providers import owner_interface as interface

FORMATS = ('structured', 'source', 'auto')
FILES = {
    'entry.vive': 'module client; import units as u; import extra; pub run(n:u.N)->u.N{return u.inc(n);}\n',
    'units.vive': 'module units; pub domain N=0..7; hidden(n)->N{return n+1;} pub inc(n:N)->N{return hidden(n);}\n',
    'extra.vive': 'module extra; domain Other=0..7; private(n)->Other{return n;} // café 🍋\n',
}


def write_files(root, files=FILES):
    for name, text in files.items():
        path = root/name; path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text)
    return root/'entry.vive'


class ContextFormats(unittest.TestCase):
    def test_complete_source_includes_unused_private_files_and_roundtrips(self):
        with tempfile.TemporaryDirectory() as directory, tempfile.TemporaryDirectory() as restored:
            path = write_files(Path(directory))
            result = context.inspect(path, 'run', output_format='source')
            self.assertEqual(result['files'], FILES)
            self.assertEqual(result['format'], 'source')
            self.assertEqual(result['revision_scope'], 'complete-module-source-graph')
            self.assertEqual(result['validation'], 'surface-check-passed')
            self.assertEqual(result['boundaries']['core_admission'], 'not-run')
            self.assertEqual(result['revision'], edit.inspect(path, 'run')['revision'])
            copied = write_files(Path(restored), result['files'])
            original, replayed = load(path), load(copied)
            self.assertEqual(original.api('run'), replayed.api('run'))
            for strategy in ('inline','shared'):
                self.assertEqual(export(original, 'run', calls=strategy)[0],
                                 export(replayed, 'run', calls=strategy)[0])
            self.assertEqual({name:(path.parent/name).read_text() for name in FILES}, FILES)

    def test_in_root_symlink_contents_reconstruct_under_logical_import_names(self):
        with tempfile.TemporaryDirectory() as directory, tempfile.TemporaryDirectory() as restored:
            root=Path(directory);path=write_files(root)
            (root/'units.vive').rename(root/'implementation.vive')
            (root/'units.vive').symlink_to('implementation.vive')
            original=load(path)
            source=context.inspect(path,'run',output_format='source')
            self.assertEqual(source['files'],FILES)
            self.assertEqual(source['revision'],edit.inspect(path,'run')['revision'])
            copied=write_files(Path(restored),source['files']);replayed=load(copied)
            self.assertEqual(original.api('run'),replayed.api('run'))
            for strategy in ('inline','shared'):
                self.assertEqual(export(original, 'run', calls=strategy)[0],
                                 export(replayed, 'run', calls=strategy)[0])
            # The returned revision binds the original checkout, including its
            # canonical paths; materialized copies need not share that revision.
            self.assertNotEqual(context.inspect(copied,'run')['revision'],source['revision'])
            self.assertTrue((root/'units.vive').is_symlink())

    def test_default_schema_and_both_auto_choices(self):
        for large in (False, True):
            with self.subTest(large=large), tempfile.TemporaryDirectory() as directory:
                path = Path(directory)/'entry.vive'
                text = 'module sample; domain N=0..7; pub run(n:N)->N{return n;}\n'
                if large:text += '\n'.join(f'unrelated{i}(n)->N{{return n;}}' for i in range(80))
                path.write_text(text)
                structured = context.inspect(path, 'run')
                self.assertEqual(structured, context.inspect(path, 'run', output_format='structured'))
                self.assertNotIn('format', structured)
                source = context.inspect(path, 'run', output_format='source')
                chosen = context.inspect(path, 'run', output_format='auto')
                self.assertEqual(chosen, structured if large else source)
                self.assertLessEqual(len(context.serialized(chosen).encode('utf-8')),
                                    min(len(context.serialized(r).encode('utf-8')) for r in (structured, source)))

    def test_invalid_selections_cannot_hide_behind_a_full_source_reply(self):
        with tempfile.TemporaryDirectory() as directory:
            path = write_files(Path(directory))
            for output_format in FORMATS:
                for entry, expand in [('absent',()), ('run',('absent',))]:
                    with self.subTest(output_format=output_format, entry=entry), self.assertRaises(edit.EditError) as caught:
                        context.inspect(path, entry, expand, output_format=output_format)
                    self.assertEqual(caught.exception.code, 'E_ENTRY')
            with self.assertRaises(edit.EditError) as caught:context.inspect(path,'run',output_format='unknown')
            self.assertEqual(caught.exception.code,'E_ARGUMENT')

    def test_invalid_unused_dependency_has_no_successful_cli_response(self):
        with tempfile.TemporaryDirectory() as directory:
            path = write_files(Path(directory), {**FILES, 'extra.vive':FILES['extra.vive'].replace('return n;', 'return missing;')})
            for output_format in FORMATS:
                with self.subTest(output_format=output_format):
                    result=subprocess.run([sys.executable,str(ROOT/'surface/tools/context.py'),str(path),
                        '--entry','run','--format',output_format],text=True,capture_output=True)
                    self.assertEqual(result.returncode,2);self.assertEqual(result.stdout,'')
                    diagnostic=json.loads(result.stderr)['diagnostic']
                    self.assertEqual(diagnostic['code'],'S_NAME');self.assertEqual(diagnostic['source'],'extra.vive')

    def test_frame_dependencies_preserve_private_names_in_each_file(self):
        sources = {
            'entry.vive': ('import helper.vive\nprivate fn add(x:word) -> r:word = x + 3\n'
                           'fn go(x:word) -> r:word = add(plus(x)?)?\n'),
            'helper.vive': ('private fn add(x:word) -> r:word = x + 1\n'
                            'fn plus(x:word) -> r:word = add(x)?\n'),
        }
        with tempfile.TemporaryDirectory() as directory:
            path = write_files(Path(directory), sources)
            result = context.inspect(path, 'go', dependencies=True)
            self.assertEqual(result['boundaries']['core_admission'], 'checked')
            functions = result['functions']
            self.assertEqual(functions['go']['calls'], ['add', 'helper.vive::plus'])
            self.assertEqual(functions['add']['body'], '= x + 3')
            self.assertEqual(functions['helper.vive::add']['body'], '= x + 1')
            self.assertEqual(context.inspect(path, 'plus')['entry'], 'helper.vive::plus')
            helper = context.inspect(path, 'helper.vive::add')
            self.assertEqual(helper['callers'], ['helper.vive::plus'])
            self.assertEqual(helper['revision'], result['revision'])
            self.assertEqual(context.inspect(path, 'go', output_format='source')['files'], sources)

    def test_standard_module_and_provider_keep_distinct_body_queries(self):
        with tempfile.TemporaryDirectory() as directory:
            def inspect(path, name, *options):
                output = subprocess.check_output([ROOT/'vive', 'context', path, '--entry', name, *options],
                                                 cwd=directory, stderr=subprocess.PIPE)
                return json.loads(output)['functions'][name]
            self.assertIn('lower_bound', inspect('std.search', 'lower')['calls'])
            self.assertIn('search_bound', inspect('std/search.vive', 'lower_bound')['calls'])
            with self.assertRaises(subprocess.CalledProcessError):
                inspect('./std/search.vive', 'lower_bound')
            with self.assertRaises(subprocess.CalledProcessError):
                inspect('std.search', 'lower', '--core-library', './std/search.vive')
            local = Path(directory)/'std/search.vive'
            local.parent.mkdir()
            local.write_text('module std.search; pub lower(x:Bool)->Bool {return x;}')
            (Path(directory)/'shared.vive').hardlink_to(local)
            self.assertEqual(inspect('std.search', 'lower')['result'], 'Bool')

    def test_visible_alias_selects_the_same_body_as_the_reported_callee(self):
        framed = {
            'entry.vive': 'module entry; import units as u; pub fn run(n:word) -> r:word = u.inc(n)?;',
            'units.vive': 'module units; pub fn inc(n:word) -> r:word = n + 1;',
        }
        mixed = {**FILES, 'entry.vive': FILES['entry.vive'] + 'pub fn copy(n:word) -> r:word = n;'}
        bridge = {**framed, 'entry.vive': 'module entry; import units as u; pub run(n:Word)->Word {return u.inc(n);}'}
        for files in (FILES, framed, mixed, bridge):
            with tempfile.TemporaryDirectory() as directory:
                path = write_files(Path(directory), files)
                caller = context.inspect(path, 'run', expand=['u.inc'])
                callee, = caller['functions']['run']['calls']
                selected = context.inspect(path, 'u.inc')
                self.assertEqual(selected['entry'], callee)
                self.assertEqual(selected['functions'][callee], caller['functions'][callee])
                self.assertEqual(selected['callers'], ['run'])

    def test_parallel_call_reports_logical_ownership_and_both_exits(self):
        result = context.inspect(ROOT/'core/std/tests/sync/results.vive', 'outcomes', expand=['arm'])
        self.assertEqual(result['functions']['outcomes']['calls'], ['arm'])
        arm = result['functions']['arm']
        self.assertEqual(arm['parameters'][0], ['job', 'Job', 'take'])
        self.assertEqual(arm['success'], [['ok', 'Accepted']])
        self.assertEqual(arm['failure'], [['error', 'Rejected']])

    def test_generated_workers_share_the_unexpanded_family(self):
        path = ROOT/'core/std/bit_count.vive'
        selected = context.inspect(path, 'bits_count_ones', expand=['bits_count_ones32'])
        key, = selected['families']
        for worker in ('bits_count_ones', 'bits_count_ones32'):
            self.assertEqual(selected['functions'][worker]['family'], key)
        family = selected['families'][key]
        self.assertEqual(family['name'], 'BitCount')
        expected = path.read_text().split('instantiate BitCount', 1)[0]
        self.assertEqual(family['declaration'], expected[expected.index('family BitCount'):])

    def test_generated_workers_keep_multiline_static_rows(self):
        table = ('static for op amount in [\n  add_one 1,\n  add_two 2\n]\n'
                 '  fn op x -> y\n    return x +% amount\n')
        with tempfile.TemporaryDirectory() as folder:
            path = write_files(Path(folder), {'entry.vive': 'places: word\n' + table + 'fn id x -> y = x\n'})
            result = context.inspect(path, 'add_one', expand=['add_two'])
        key, = result['families']
        self.assertEqual({row['family'] for row in result['functions'].values()}, {key})
        self.assertEqual(result['families'][key]['declaration'], table)

    def test_indirect_method_contract_does_not_promise_an_expandable_body(self):
        path = ROOT/'core/std/accumulate.vive'
        result = context.inspect(path, 'accumulate_bytes')
        target, = result['functions']['accumulate_bytes']['calls']
        row = result['functions'][target]
        self.assertEqual((row['interface'], row['method']), ('Accumulate', 'push'))
        self.assertEqual(row['body'], context.inspect(path, target)['functions'][target]['body'])

    def test_frame_nominals_use_caller_aliases_and_keep_the_lender(self):
        path = ROOT/'core/tests/integration/typed_modules/reader.vive'
        signature, = request('signature', path=path, entry='db.read_hit')['signatures']
        types = [p['type'] for p in signature['parameters']]
        self.assertEqual(types, ['ref<db.Index<T>>', 'db.Hit<T>@map'])
        selected = context.inspect(path, 'db.read_hit')
        row = selected['functions'][selected['entry']]
        self.assertEqual([p[1] for p in row['parameters']], types)
        self.assertEqual(row['success'][0], ['value', 'ref<T>@map'])

    def test_dependencies_cross_value_and_place_calls_in_both_directions(self):
        path = ROOT/'core/tests/integration/typed_modules/mixed.vive'
        result = context.inspect(path, 'test', dependencies=True)
        self.assertEqual(result['omitted_functions'], 0)
        self.assertEqual(result['functions']['test']['calls'], ['round'])
        value = result['functions']['round']
        self.assertEqual((value['result'], value['calls']), ('Temp', ['next']))
        self.assertEqual(result['domains']['Temp'], [0, 9])
        self.assertIn('x +% 1', result['functions']['next']['body'])
        selected = context.inspect(path, 'round')
        self.assertEqual(selected['callers'], ['test'])
        self.assertEqual(selected['functions']['round'], value)
        self.assertEqual(selected['boundaries']['core_admission'], 'checked')
        self.assertEqual(selected['revision'], result['revision'])

    def test_value_selection_still_checks_frame_bodies(self):
        with tempfile.TemporaryDirectory() as directory:
            source = ("module mixed;\ndomain N=0..7;\npub value(n:N)->N { return n; }\n"
                      "pub fn copy_word(x:word) -> y:word { y = x; }\n")
            path = write_files(Path(directory), {'entry.vive': source})
            selected = context.inspect(path, 'value')
            self.assertEqual(selected['functions']['value']['body'], '{ return n; }')
            path.write_text(source.replace('y = x;', 'y = missing;'))
            with self.assertRaisesRegex((RuntimeError, context.Diagnostic), 'missing'):
                context.inspect(path, 'value', output_format='source')

    def test_private_dependency_edit_binds_revision_without_changing_api(self):
        with tempfile.TemporaryDirectory() as directory:
            path=write_files(Path(directory));api=load(path).api('run')
            before={kind:context.inspect(path,'run',output_format=kind) for kind in FORMATS}
            dependency=path.parent/'units.vive';dependency.write_text(FILES['units.vive'].replace('n+1','n+2'))
            self.assertEqual(load(path).api('run'),api)
            for kind in FORMATS:
                self.assertNotEqual(context.inspect(path,'run',output_format=kind)['revision'],before[kind]['revision'])
            self.assertEqual(context.inspect(path,'run',output_format='source')['files']['units.vive'],dependency.read_text())

    def test_owned_source_keeps_external_provider_and_custody_limits(self):
        base=ROOT/'surface/tests/resources/owned'
        library=ProviderSource(base/'library.vive',interface())
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'owned.vive'
            text=(base/'program.vive').read_text().split('sum Report')[0]+'inspect(edit h:ExitResource)->Value{return 0;}'
            path.write_text(text)
            result=context.inspect(path,'inspect',library=library,output_format='source')
            self.assertEqual(result['files'],{'owned.vive':text})
            self.assertIn('compiler and libraries unbound',result['boundaries']['revision'])
            self.assertEqual(result['boundaries']['custody'],'no flow-sensitive obligation map')
            self.assertEqual(result['boundaries']['core_admission'],'not-run')
            for kind in FORMATS:
                with self.assertRaises(edit.EditError):context.inspect(path,'close_owner',library=library,output_format=kind)

    def test_cli_exact_unicode_snapshot_and_read_only_operation(self):
        with tempfile.TemporaryDirectory() as directory:
            path=write_files(Path(directory));before={name:(path.parent/name).stat().st_mtime_ns for name in FILES}
            for kind in FORMATS:
                run=subprocess.run([str(ROOT/'vive'), 'context', str(path),
                    '--entry','run','--dependencies','--format',kind],text=True,capture_output=True,check=True)
                self.assertEqual(json.loads(run.stdout),context.inspect(path,'run',dependencies=True,output_format=kind))
            self.assertEqual(before,{name:(path.parent/name).stat().st_mtime_ns for name in FILES})
            self.assertEqual(context.inspect(path,'run',output_format='source')['files']['extra.vive'],FILES['extra.vive'])


if __name__=='__main__':unittest.main()
