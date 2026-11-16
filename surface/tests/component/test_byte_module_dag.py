"""Byte-view authority across reachable modules in the native Surface frontend."""
from contextlib import contextmanager
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load, request

ROOT=Path(__file__).resolve().parents[3]
HERE=ROOT/'surface/tests/libraries/byte-module-dag'


class ByteModuleDAG(unittest.TestCase):
    @contextmanager
    def project(self,family='diamond'):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory)
            if family=='diamond':
                for path in (HERE/'diamond').glob('*.vive'):shutil.copy2(path,root/path.name)
                entry=root/'source.vive'
            else:
                (root/'std').mkdir()
                for name in ['bytes','be']:shutil.copy2(ROOT/'surface/std'/(name+'.vive'),root/'std'/(name+'.vive'))
                entry=root/'sibling.vive';shutil.copy2(HERE/'sibling.vive',entry)
            yield root,entry

    def test_sibling_diamond_domains_and_both_emission_routes(self):
        for family,entries in [('sibling',['paint_put','flip','read']),('diamond',['twice','once','read'])]:
            with self.project(family) as (_,entry):
                checked=load(entry)
                self.assertEqual(set(checked.api()['functions']),set(entries))
                self.assertNotIn('types.Unused',checked.api('read')['domains'])
                for name in entries:
                    for calls in ('inline','shared'):
                        text,mapping=export(checked,name,calls=calls)
                        self.assertTrue(text);self.assertTrue(mapping)

    def test_all_unselected_excluded_declarations_are_checked(self):
        additions=[
            'unused()->Byte;',
            'unused(view input:Words)->Byte {return Byte(0);}',
            'unused(view input:host Order)->Byte {return Byte(0);}',
        ]
        for addition in additions:
            with self.subTest(addition=addition), self.project() as (root,entry):
                path=root/'types.vive';path.write_text(path.read_text()+'\n'+addition+'\n')
                with self.assertRaises(Diagnostic) as error:load(entry)
                self.assertEqual(error.exception.code,'S_VIEW')

    def test_unused_copyable_record_is_adopted_without_public_exposure(self):
        # The frozen first-profile refusal remains historical; S-RECORD-005
        # admits this exact valid value-only leaf, without changing its API.
        with self.project() as (root,entry):
            before=load(entry).api('twice')
            path=root/'types.vive'
            path.write_text(path.read_text()+'\nrecord Hidden {value:Byte;}\n')
            checked=load(entry)
            self.assertIn('types.Hidden',checked.observation['records'])
            self.assertEqual(checked.api('twice'),before)

    def test_raw_scalar_root_and_private_member_refusals(self):
        with self.project() as (_,entry), self.assertRaises(Diagnostic):load(entry,source_profile='control')
        with self.project('sibling') as (_,entry):
            entry.write_text('module sibling; import std.bytes as b; import std.be as be; '
                'pub scalar()->be.Word {return be.Word(1);}')
            with self.assertRaises(Diagnostic):load(entry)
        with self.project('sibling') as (_,entry):
            entry.write_text(entry.read_text().replace('be.Width(2)','be.Byte(2)'))
            with self.assertRaises(Diagnostic) as error:load(entry)
            self.assertEqual(error.exception.code,'S_VISIBILITY')

    def test_loader_cycle_missing_dependency_and_forwarding_refusals(self):
        for variant in ['cycle','missing','forwarding']:
            with self.subTest(variant=variant),self.project('sibling') as (root,entry):
                if variant=='cycle':
                    path=root/'std/be.vive';path.write_text(path.read_text().replace('module std.be;','module std.be; import sibling;'))
                elif variant=='missing':(root/'std/be.vive').unlink()
                else:entry.write_text(entry.read_text()+'\npub alias=be.read(width:2);\n')
                with self.assertRaises(Diagnostic):load(entry)

    def test_diamond_edges_are_rechecked_from_the_current_sources(self):
        edits = [
            ('missing dependency','left.vive','import cell;','import missing;','S_IMPORT'),
            ('duplicate qualifier','source.vive','import right;','import right as left;','S_IMPORT'),
            ('stale alias','source.vive','import left;','import left as other;','S_IMPORT'),
            ('private target','left.vive','pub bump(','bump(','S_VISIBILITY'),
            ('unknown public member','source.vive','left.bump(input)','left.ghost(input)','S_VISIBILITY'),
            ('reachable cycle','types.vive','module types;','module types; import cell;','S_IMPORT'),
        ]
        for label, name, before, after, code in edits:
            with self.subTest(label=label), self.project() as (root,entry):
                program = load(entry)
                graph = request('authoring-graph', path=entry)
                self.assertEqual({f['logical'] for f in graph['files']},
                                 {'source.vive','left.vive','right.vive','cell.vive','types.vive'})
                path = root/name
                source = path.read_text()
                self.assertIn(before,source)
                path.write_text(source.replace(before,after,1))
                with self.assertRaises(Diagnostic) as caught:
                    export(program,'twice')
                self.assertEqual(caught.exception.code,code)

    def test_disconnected_cycle_cannot_supply_a_declaration_to_the_root(self):
        with self.project() as (root,entry):
            (root/'cell.vive').write_text('module cell; import left;')
            entry.write_text('module diamond; import types as t; '
                             'pub run(edit input:Bytes)->t.Byte {return left.bump(input);}')
            with self.assertRaises(Diagnostic) as caught:
                load(entry)
            self.assertEqual(caught.exception.code,'S_IMPORT')

    def test_type_only_dependency_needs_no_artificial_byte_API(self):
        with self.project() as (root,entry):
            entry.write_text('module source; import types as t; '
                'pub run(edit input:Bytes)->t.Byte {input[0]=7;return t.Byte(input[0]);}')
            checked=load(entry)
            self.assertEqual(set(checked.api()['functions']),{'run'})

    def test_existing_loader_module_budget_stays_in_force(self):
        for count,accepted in [(31,True),(32,False)]:
            with self.subTest(dependencies=count),tempfile.TemporaryDirectory() as directory:
                root=Path(directory)
                for i in range(count):(root/f'leaf{i}.vive').write_text(f'module leaf{i}; pub domain N=0..1;')
                entry=root/'source.vive'
                entry.write_text('module source; '+''.join(f'import leaf{i}; ' for i in range(count))+
                    'pub domain Byte=0..255; pub run(edit input:Bytes)->Byte {return Byte(0);}')
                if accepted:load(entry)
                else:
                    with self.assertRaises(Diagnostic) as error:load(entry)
                    self.assertEqual(error.exception.code,'S_LIMIT')

    def test_alias_sharing_preserves_canonical_identity(self):
        with self.project() as (_,entry):
            before=load(entry).api('twice')
            text=entry.read_text().replace('import left;','import left; import left as again;')
            entry.write_text(text.replace('first:=left.bump(input)','first:=again.bump(input)'))
            self.assertEqual(load(entry).api('twice'),before)

    def test_changing_shallow_imports_into_a_deep_chain_rechecks_depth(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory)
            for i in range(17):
                (root/f'leaf{i}.vive').write_text(f'module leaf{i}; pub domain N=0..1;')
            entry=root/'source.vive'
            run='pub domain Byte=0..255; pub run(edit input:Bytes)->Byte {return Byte(0);}'
            entry.write_text('module source; '+''.join(f'import leaf{i}; ' for i in range(17))+run)
            program=load(entry)
            entry.write_text('module source; import leaf0; '+run)
            for i in range(16):
                (root/f'leaf{i}.vive').write_text(f'module leaf{i}; import leaf{i+1}; pub domain N=0..1;')
            with self.assertRaises(Diagnostic) as caught:
                program.api('run')
            self.assertEqual(caught.exception.code,'S_LIMIT')

    def test_unimported_record_cannot_become_a_valid_dependency(self):
        with self.project() as (root,entry):
            program=load(entry)
            (root/'hidden.vive').write_text('module hidden; pub domain N=0..255; pub record Hidden {value:N;}')
            path=root/'types.vive'
            path.write_text(path.read_text()+'\nrecord UsesHidden {value:hidden.Hidden;}\n')
            with self.assertRaises(Diagnostic) as caught:
                program.api('twice')
            self.assertEqual(caught.exception.code,'S_IMPORT')

    def test_graph_replay_checks_every_dependency_without_count_syntax(self):
        with self.project() as (root,entry):
            program=load(entry)
            graph=request('authoring-graph',path=entry)
            files={row['logical']:row['source'] for row in graph['files']}
            self.assertTrue(all('for ' not in text for text in files.values()))
            before=program.api('twice')
            changed=dict(files)
            changed['cell.vive']=changed['cell.vive'].replace('pub observe(','observe(')
            with self.assertRaises(Diagnostic) as caught:
                request('api',path=entry,files=changed,entry='twice')
            self.assertEqual(caught.exception.code,'S_VISIBILITY')
            self.assertEqual(request('api',path=entry,files=files,entry='twice'), before)


if __name__=='__main__':unittest.main()
