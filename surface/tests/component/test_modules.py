"""Independent visibility corpus and filesystem/dependency holdouts."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load, request
from surface.tools.authored_source import Graph


HERE = Path(__file__).resolve().parents[1] / 'modules'


class Modules(unittest.TestCase):
    def test_imported_value_helpers_preserve_local_frame_names(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "root.vive"
            (root.parent / "helpers.vive").write_text(
                "module helpers; pub identity(b:Bool)->Bool { return b; }")
            root.write_text("module root; import helpers;\n"
                            "pub fn surface_link_0(val n:word)->value:word { value = 42; }\n"
                            "pub run(flag:Bool)->Bool { return helpers.identity(flag); }")
            run = request("run", path=root, entry="run", inputs=[True])["observation"]
            self.assertEqual(run, {"status": "ok", "value": True})
            frame = request("run", path=root, entry="surface_link_0", inputs=[1])["observation"]
            self.assertEqual(frame, {"status": "ok", "value": 42, "result": 42})

    def test_concise_body_returns_the_selected_imported_outcome(self):
        source = """module entry;
        import units as u;
        twice(x) => x+x;
        pub run(n:u.N) -> u.N => match u.bump(n) {
            Ok(next) => twice(next);
            Err(_) => 0;
        };"""
        for n, expected in [(2, {'status': 'ok', 'value': 6}), (3, {'status': 'trap'}),
                            (7, {'status': 'ok', 'value': 0})]:
            with self.subTest(n=n):
                result = request('run', path=HERE/'fixtures/entry.vive', source=source, entry='run', inputs=[n])
                self.assertEqual(result['observation'], expected)

    def test_logical_signature_suggests_a_call_with_an_exact_default(self):
        fields = dict(path='defaults.vive',
                      source='fn step(x:word, n:word=0x123456789abcdef) -> y:word => x ^ n\n')
        sig = request('signature', **fields, entry='step')['signatures'][0]
        mask = 0x123456789abcdef
        self.assertEqual(sig['parameters'][1]['default'], str(mask))
        call = sig['calls'][0]['text']
        fields['source'] += f'pub fn go(x:word):word\n  {call}\n  return y\n'
        result = request('run', **fields, entry='go', inputs=[1])
        self.assertEqual(result['observation']['result'], str(mask ^ 1))

    def test_signature_for_a_returned_group_member(self):
        source = "signature Input take x:word n:word\nfn bump(..a:Input) -> a.x => a.x +% a.n\n"
        row = request('signature', path='take.vive', source=source, entry='bump')['signatures'][0]
        forms = {call['form']: call['text'] for call in row['calls']}
        for form in ('binding', 'assignment'):
            call = forms[form]
            caller = f"pub fn probe(..a:Input):word\n  {call}\n  return {call.split()[0]}\n"
            run = request('run', path='take.vive', source=source + caller, entry='probe', inputs=[7, 9])
            self.assertEqual(run['observation']['result'], 16)

    def test_conditional_operand_checks_both_arms_and_runs_one(self):
        source = """module entry; import units as u;
        pub run(n d:u.N) -> u.N => n + (if d == 0 then 1 else 1/d);"""
        path = HERE / 'fixtures/entry.vive'
        for inputs, expected in [([6, 0], {'status': 'ok', 'value': 7}),
                                 ([6, 2], {'status': 'ok', 'value': 6}),
                                 ([7, 0], {'status': 'trap'})]:
            with self.subTest(inputs=inputs):
                result = request('run', path=path, source=source, entry='run', inputs=inputs)
                self.assertEqual(result['observation'], expected)
        with self.assertRaises(Diagnostic) as caught:
            request('check', path=path, source=source.replace('then 1', 'then u.E(1)'))
        self.assertEqual(caught.exception.code, 'S_TYPE')

    def test_mixed_signatures_preserve_value_contracts_and_logical_calls(self):
        path = HERE.parents[2] / 'core/tests/integration/typed_modules/mixed.vive'
        rows = {s['name']: s for s in request('signature', path=path)['signatures']}
        self.assertEqual(rows['round']['parameters'][0]['type'], 'Temp')
        self.assertEqual(rows['next']['kind'], 'logical')
        call = rows['round']['calls'][0]['text']
        source = path.read_text().replace('invoke round(x, answer)?;', f'answer = {call}?;')
        result = request('run', path=path, source=source, entry='test', inputs=[2])
        self.assertEqual(result['observation']['value'], 3)

    def test_mixed_value_aliases_hide_generated_workers(self):
        fields = dict(path='mixed.vive', files={
            'place.vive': 'module place; pub fn inc(n:word) -> r:word = n +% 1;',
            'a.vive': 'module a; pub maybe(x:Bool)->Bool !{spawn} { return x; }',
        }, source=('module mixed; import a as h; import place as p; '
                   'pub run(x:Bool)->Bool !{spawn} { return h.maybe(x); }'
                   'pub fn copy(x:word) -> y:word { y = x; }'))
        rows = {s['name']: s for s in request('signature', **fields)['signatures']}
        self.assertEqual(set(rows), {'run', 'h.maybe', 'p.inc', 'copy'})
        self.assertEqual(rows['h.maybe']['effects'], ['spawn'])
        self.assertEqual(request('signature', **fields, entry='h.maybe')['signatures'], [rows['h.maybe']])

    def test_value_library_import_and_project_override(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            entry = root / 'entry.vive'
            entry.write_text('module entry; import std.order as o; pub domain N=0..9; '
                             'pub choose(a:N,b:N)->N {return o.max(a,b);}')
            call = dict(path=str(entry), entry='choose', inputs=[2, 5])
            self.assertEqual(request('run', **call)['observation']['value'], 5)
            graph = Graph(entry, entry.read_bytes())
            self.assertTrue(graph.unchanged())
            self.assertEqual(graph.sources(), graph.source_files())
            replacement = 'module std.order; pub max[T](a:T,b:T)->T { return a; }'
            self.assertEqual(request('run', **call, files={'std/order.vive': replacement})
                             ['observation']['value'], 2)
            (root / 'std').mkdir()
            (root / 'std/order.vive').write_text(replacement)
            self.assertFalse(graph.unchanged())
            self.assertEqual(request('run', **call)['observation']['value'], 2)

    def test_named_library_query_respects_an_unsaved_project_module(self):
        files = {'std/search.vive': 'module std.search; pub ready()->Bool {return true;}'}
        response = request('run', path='std.search', files=files, entry='ready')
        self.assertTrue(response['observation']['value'])

    def test_bundled_owners_share_a_checked_provider_closure(self):
        with tempfile.TemporaryDirectory() as directory:
            entry = Path(directory) / 'client.vive'
            entry.write_text('''module client;
import std.vector as v;
import std.deque as d;
pub main() -> Bool {
  match v.init(4) {
    Err(_) => { return false; }
    Ok(vec) => {
      done := v.release(vec);
      match d.init(2) {
        Err(_) => { return false; }
        Ok(queue) => { gone := d.release(queue); return true; }
      }
    }
  }
}
''')
            self.assertTrue(request('run', path=entry)['observation']['value'])
            # An explicit provider replaces the whole inferred selection.
            with self.assertRaises(Diagnostic) as refused:
                request('check', path=entry, provider=HERE.parents[2] / 'core/std/vector_transfer.vive')
            self.assertEqual(refused.exception.code, 'S_LIBRARY')
            outer = entry.with_name('outer.vive')
            outer.write_text('import ./client\n')
            captured = Graph(outer, outer.read_bytes())
            providers = Graph(entry, entry.read_bytes()).inferred_providers
            self.assertLessEqual(set(providers), {path for path, _ in captured.files.values()})

    def test_standard_import_and_quoted_namesake_keep_both_sources(self):
        with tempfile.TemporaryDirectory() as directory:
            entry = Path(directory) / 'entry.vive'
            local = entry.parent / 'std/bit_count.vive'
            local.parent.mkdir()
            named = 'import std.bit_count as bundled\n'
            quoted = 'import "std/bit_count.vive" as project\n'
            for imports in (named + quoted, quoted + named):
                entry.write_text(imports + 'pub fn run(n:word):word => '
                                 'bundled.bits_count_ones(n)? + project.bits_count_ones(n)?\n')
                local.write_text('pub fn bits_count_ones(n:word):word => 30\n')
                graph = Graph(entry, entry.read_bytes())
                self.assertTrue(graph.unchanged())
                self.assertEqual(graph.source_files()['std/bit_count.vive'], local.read_text())
                self.assertEqual(request('run', path=entry, entry='run', inputs=[3])['observation']['result'], 32)
                local.write_text('pub fn bits_count_ones(n:word):word => 40\n')
                self.assertFalse(graph.unchanged())

    def test_physical_library_override_invalidates_a_transitive_capture(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'app').mkdir()
            entry = root / 'app/entry.vive'
            entry.write_text('import ../helper.vive\nfn go n:word -> :word = count(n)?\n')
            (root / 'helper.vive').write_text('import std/bit_count.vive\n'
                                              'fn count n:word -> :word = bits_count_ones(n)?\n')
            call = dict(path=str(entry), entry='go', inputs=[3])
            self.assertEqual(request('run', **call)['observation']['value'], 2)
            graph = Graph(entry, entry.read_bytes())
            self.assertTrue(graph.unchanged())
            self.assertIn('../std/bit_count.vive', graph.sources())
            (root / 'std').mkdir()
            (root / 'std/bit_count.vive').write_text('fn bits_count_ones n:word -> :word = 30\n')
            self.assertFalse(graph.unchanged())
            self.assertEqual(request('run', **call)['observation']['value'], 30)

    def test_requested_entry_retarget_invalidates_an_equal_byte_graph(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            for name in ('first', 'second'):
                target = root / name
                target.mkdir()
                (target / 'entry.vive').write_text('module entry; pub run(x:Bool)->Bool { return x; }\n')
            alias = root / 'active'
            alias.symlink_to('first', target_is_directory=True)
            requested = alias / 'entry.vive'
            graph = Graph(requested, requested.read_bytes())
            self.assertTrue(graph.unchanged())

            replacement = root / 'next'
            replacement.symlink_to('second', target_is_directory=True)
            replacement.replace(alias)
            self.assertFalse(graph.unchanged())

    def fixture(self, root):
        root.mkdir(exist_ok=True)
        for path in (HERE/'fixtures').glob('*.vive'):
            shutil.copy(path,root/path.name)
        return root/'entry.vive'

    def test_frozen_visibility_nominality_and_loading_refusals(self):
        cases=json.loads((HERE/'rejections.json').read_text())['cases']
        for case in cases:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                root=Path(directory);entry=self.fixture(root)
                entry.write_text(case['source'])
                for path,text in case['files'].items():(root/path).write_text(text)
                with self.assertRaises(Diagnostic) as caught:load(entry)
                self.assertEqual(caught.exception.code,case['diagnostic'])
                self.assertIn(caught.exception.token.source,
                              {'entry.vive','units.vive','b.vive'})

    def test_alias_diamond_private_names_and_closed_api(self):
        checked=load(HERE/'fixtures/entry.vive')
        path = HERE/'fixtures/entry.vive'
        self.assertEqual(len(Graph(path, path.read_bytes()).source_files()), 5)
        api=checked.api('alias')
        self.assertEqual(api['domains'],{'units.N':[0,7],'units.E':[0,1]})
        self.assertEqual(api['functions']['alias']['result'],{'Result':['units.N','units.E']})
        self.assertEqual(set(checked.functions['diamond']['calls']),{'left.forward','right.forward'})
        self.assertEqual(set(checked.functions['left.adjust']['calls']),{'left.step'})
        self.assertEqual(set(checked.functions['right.adjust']['calls']),{'right.step'})
        self.assertNotIn('units.Small',checked.api()['domains'])
        self.assertNotIn('left.step',checked.api()['functions'])
        for name in ('left.forward','right.forward'):
            self.assertEqual(checked.functions[name]['result'], {'Result':['units.N','units.E']})
        with tempfile.TemporaryDirectory() as directory:
            entry=self.fixture(Path(directory))
            entry.write_text(entry.read_text().replace('as u;', 'as q;').replace('u.', 'q.'))
            self.assertEqual(load(entry).api(),checked.api())

    def test_signature_finds_and_expands_library_templates(self):
        files = {
            'entry.vive': 'imports guide\nfn ViewFold(): word = 5\n',
            'guide.vive': 'pub import std/fold.vive\npub import std/insertion_sort.vive\n',
        }
        with tempfile.TemporaryDirectory() as folder:
            user = dict(path=str(Path(folder) / 'entry.vive'), files=files)
            report = request('signature', **user, entry='ViewFold')
            function, = report['signatures']
            fold, = report['templates']
            self.assertEqual(function['scope'], 'local')
            self.assertEqual((fold['kind'], fold['scope']), ('family', 'imported'))
            self.assertEqual(fold['parameters'][-1], {'name': 'width', 'default': '0'})
            sort, = request('signature', **user, entry='SortBy')['templates']
            self.assertTrue(sort['requires_body'])
            files['entry.vive'] += f"""type Item = word
type State = word
private combine(a b:word): word = a * 10 + b
{fold['calls'][0]['text']}
fn sorted(): word
  let rows:word[3] = .(3 2 1)
  end = 3
  {sort['calls'][0]['text']}
    if prior <= item break
  name(rows[..], 0)?
"""
            self.assertEqual(request('run', **user, entry='sorted', inputs=[])['observation']['value'], 123)

    def test_template_query_uses_the_callers_scope(self):
        files = {
            'entry.vive': 'imports guide\nfragment Copy x y:word\n  x = y\n',
            'guide.vive': 'imports hidden\nfragment Copy out\n  out = 0\nprivate keep(): word = 9\n',
            'hidden.vive': 'fragment Inner x\n  x = 1\n',
        }
        with tempfile.TemporaryDirectory() as folder:
            user = dict(path=str(Path(folder) / 'entry.vive'), files=files)
            copy, = request('signature', **user)['templates']
            self.assertEqual(copy['scope'], 'local')
            self.assertEqual(copy['parameters'][1], {'name': 'y', 'type': 'word'})
            for entry, error in [('Inner', 'S_SIGNATURE'), ('keep', 'S_VISIBILITY')]:
                with self.assertRaises(Diagnostic) as refused:
                    request('signature', **user, entry=entry)
                self.assertEqual(refused.exception.code, error)

    def test_header_splice_keeps_the_declaring_scope_and_loan(self):
        files = {
            'entry.vive': 'imports facade\n',
            'facade.vive': 'pub imports source\ninstantiate Both\n',
            'source.vive': """places: u32
pub signature Row data:bytes edit part:bytes@data
family Both
  pub signature Pair(..left:Row, ..right:Row, count:u32=2)
""",
        }
        with tempfile.TemporaryDirectory() as folder:
            user = dict(path=str(Path(folder) / 'entry.vive'), files=files)
            pair, = request('signature', **user, entry='Pair')['templates']
            site = pair['declaration']
            self.assertEqual((Path(site['file']).name, site['line'], site['column']), ('source.vive', 4, 3))
            self.assertEqual(pair['parameters'][3], {'name': 'right.part', 'mode': 'edit', 'type': 'bytes@right.data'})
            self.assertEqual(pair['parameters'][-1]['default'], '2')
            files['entry.vive'] += f"fn count_rows {pair['calls'][0]['text']} -> n:u32 = count\n"
            fn, = request('signature', **user, entry='count_rows')['signatures']
            self.assertEqual(fn['parameters'], pair['parameters'])

    def test_check_and_signature_share_logical_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root/'types.vive').write_text('host Sample value:word\n')
            path = root/'read.vive'
            path.write_text('import types.vive\n# A borrowed application record\n'
                            'fn read_sample(s:Sample) -> y:word = s.value\n')
            sig = request('signature', path=str(path))
            self.assertIn('read_sample', [s['name'] for s in sig['signatures']])
            self.assertEqual(request('check', path=str(path))['core_admission'], 'checked')

    def test_signature_call_forms_resolve_in_the_callers_scope(self):
        entry = HERE / 'fixtures/entry.vive'
        report = request('signature', path=str(entry))
        names = {s['name']: s for s in report['signatures']}
        self.assertNotIn('u.step', names)
        self.assertNotIn('units.bump', names)
        self.assertEqual(names['u.bump']['declaration'], names['again.bump']['declaration'])
        row = names['again.bump']
        result = row['success'][0]['type']
        self.assertEqual(result, 'Result[u.N,u.E]')
        self.assertEqual(names['converted']['parameters'][0]['type'], 'Wide')
        arg = row['parameters'][0]['type']
        expr = row['calls'][0]['text']
        self.assertTrue(expr.startswith('again.'))
        source = entry.read_text().replace('pub run(n:u.N) -> Result[u.N,u.E] { return u.bump(n); }',
                                           f'pub run(n:{arg}) -> {result} {{ return {expr}; }}')
        self.assertEqual(load(entry, source=source).functions['run']['calls'], ['units.bump'])

    def test_signature_templates_publish_imported_results_on_both_edges(self):
        files = {
            'provider.vive': """places: word
pub proc update(?second, edit counter, ?first) -> first second ! first
  if counter == 0
    fail 99
  counter = counter +% 1
  return counter, 3
""",
            'bridge.vive': """import provider
places: word
pub proc forward(?second, edit counter, ?first) -> first second ! first
  TODO
""",
            'entry.vive': """import bridge
pub fn run(x:word):word
  counter := x
  TODO
  return first *% 10 +% second +% counter
  refused:
  return first
""",
        }
        with tempfile.TemporaryDirectory() as directory:
            for caller, target, form in [('bridge.vive', 'provider.update', 'assignment'),
                                         ('entry.vive', 'bridge.forward', 'explicit')]:
                report = request('signature', path=str(Path(directory) / caller), files=files, entry=target)
                sig, = report['signatures']
                self.assertEqual(sig['parameters'][0]['mode'], 'edit')
                template = next(c['text'] for c in sig['calls'] if c['form'] == form)
                files[caller] = files[caller].replace('TODO', template)
            for x, value in [(4, 58), (0, 99)]:
                result = request('run', path=str(Path(directory) / 'entry.vive'),
                                 files=files, entry='run', inputs=[x])
                self.assertEqual(result['observation']['result'], value)

    def test_dependency_edit_changes_snapshot_not_unchanged_public_contract(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);entry=self.fixture(root)
            old=load(entry)
            graph=Graph(entry, entry.read_bytes())
            self.assertTrue(graph.unchanged())
            dependency=root/'units.vive'
            dependency.write_text(dependency.read_text().replace('n + 1','n + 2'))
            self.assertFalse(graph.unchanged())
            new=load(entry)
            self.assertEqual(old.api(),new.api())
            new_files = Graph(entry, entry.read_bytes()).source_files()
            self.assertNotEqual(graph.source_files(),new_files)
            self.assertIn('n + 1',graph.source_files()['units.vive'])
            self.assertIn('n + 2',new_files['units.vive'])

    def test_dependency_locations_survive_both_emission_strategies(self):
        for strategy in ('inline','shared'):
            checked=load(HERE/'fixtures/entry.vive')
            text,mapping=export(checked, 'narrowed', calls=strategy)
            self.assertTrue(text)
            self.assertEqual({r['source'] for r in mapping},{'entry.vive','units.vive'})
            self.assertTrue(any(r['source']=='units.vive' and r['line']==11 for r in mapping))

    def test_diagnostic_like_filename_preserves_the_authored_token(self):
        for path in ('S_NAME.vive', 'demo:3:4: S_bad.vive'):
            with self.subTest(path=path):
                with self.assertRaises(Diagnostic) as caught:
                    request('check', path=path, source='module demo;\npub f() -> Bool => typo;')
                problem = caught.exception
                self.assertEqual((problem.code, problem.token.source, problem.token.line, problem.token.text),
                                 ('S_NAME', path, 2, 'typo'))

    def test_nested_paths_and_symlink_escape(self):
        with tempfile.TemporaryDirectory() as directory:
            parent=Path(directory);root=parent/'project';root.mkdir()
            (root/'pkg').mkdir()
            (root/'pkg/types.vive').write_text('module pkg.types; pub domain N=0..7;')
            entry=root/'entry.vive'
            entry.write_text('module entry; import pkg.types as t; pub run(n:t.N)->t.N{return n;}')
            self.assertEqual(load(entry).api('run')['domains'],{'pkg.types.N':[0,7]})
            outside=parent/'outside.vive'
            outside.write_text('module escape; pub domain N=0..7;')
            (root/'escape.vive').symlink_to(outside)
            entry.write_text('module entry; import escape; pub run(n:escape.N)->escape.N{return n;}')
            with self.assertRaises(Diagnostic) as caught:load(entry)
            self.assertEqual(caught.exception.code,'S_IMPORT')
            self.assertIn('escapes',caught.exception.message)

    def test_import_chain_and_direct_import_agree_on_shared_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            entry = root / 'entry.vive'
            for count in (31, 32):
                leaf = f'm{count-1}'
                for i in range(count-1):
                    (root/f'm{i}.vive').write_text(
                        f'module m{i}; import m{i+1}; pub read = m{i+1}.read();' + ' ' * 10000)
                (root/f'{leaf}.vive').write_text(
                    f'module {leaf}; pub domain Digit=0..9; pub read()->Digit{{return 7;}}' + ' ' * 70000)
                for imports in (f'import {leaf}; import m0;', f'import m0; import {leaf};'):
                    entry.write_text(f'module entry; {imports} pub run()->{leaf}.Digit{{return m0.read();}}')
                    self.assertEqual(len(Graph(entry, entry.read_bytes()).source_files()), count+1)
                    result = request('run', path=str(entry), entry='run', inputs=[])
                    self.assertEqual(result['observation']['value'], 7)


if __name__=='__main__':unittest.main()
