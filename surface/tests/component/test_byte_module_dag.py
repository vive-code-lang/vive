"""Original Source and reconstructed Linked byte graph authority."""
from contextlib import contextmanager
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.model import RecordType
from surface.compiler.pattern_bindings import nodes
from surface.compiler.modules import load
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared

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

    def capture(self,entry):
        saved={}
        def receiver(*args,**kwargs):
            saved['parsed']=deepcopy(kwargs['parsed'])
            saved['profile']=kwargs.get('source_profile')
            return Checked(*args,**kwargs)
        with patch('surface.compiler.modules.Checked',side_effect=receiver):value=load(entry)
        return value,saved

    def test_sibling_diamond_domains_and_both_emission_routes(self):
        for family,entries in [('sibling',['paint_put','flip','read']),('diamond',['twice','once','read'])]:
            with self.project(family) as (_,entry):
                checked=load(entry)
                self.assertEqual(set(checked.api()['functions']),set(entries))
                self.assertNotIn('types.Unused',checked.api('read')['domains'])
                for name in entries:
                    for shared in (False,True):
                        text,mapping=emit_shared(checked,name) if shared else Emitter(checked).program_export(name)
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
            self.assertIn('types.Hidden',checked.records)
            self.assertEqual(checked.api('twice'),before)

    def test_raw_scalar_root_and_private_member_refusals(self):
        with self.project() as (_,entry), self.assertRaises(Diagnostic):load(entry,source_profile=SourceProfile.CONTROL)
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

    def test_real_Linked_partition_tampering_cannot_grant_authority(self):
        with self.project() as (_,entry):_,saved=self.capture(entry)
        parsed=saved['parsed'];parts=parsed.count_authority
        names={part.module for part in parts};self.assertEqual(names,{'diamond','left','right','cell','types'})
        def check(parts,**changes):
            altered=deepcopy(parsed);altered.count_authority=parts
            for key,value in changes.items():setattr(altered,key,value)
            with self.assertRaises(Diagnostic):Checked('',parsed=altered,source_profile=saved['profile'])
        check(parts[:-1])
        check((*parts,parts[0]))
        check(tuple(replace(p,aliases=(('bad','absent'),)) if p.module=='diamond' else p for p in parts))
        check(tuple(replace(p,aliases=(('dup','left'),('dup','right'))) if p.module=='diamond' else p for p in parts))
        check(tuple(replace(p,public=p.public|frozenset({'ghost'})) if p.module=='diamond' else p for p in parts))
        # A connected backedge must reject independently of the source loader.
        check(tuple(replace(p,aliases=(('again','diamond'),)) if p.module=='types' else p for p in parts))
        # One apparent root does not authorize a disconnected cycle.
        disconnected={'diamond':(('t','types'),),'types':(),
            'left':(('r','right'),),'right':(('c','cell'),),'cell':(('l','left'),)}
        check(tuple(replace(p,aliases=disconnected[p.module]) for p in parts),dag_approved=True)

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

    def test_Linked_depth_budget_is_checked_after_reconstruction(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory)
            for i in range(17):(root/f'leaf{i}.vive').write_text(f'module leaf{i}; pub domain N=0..1;')
            entry=root/'source.vive'
            entry.write_text('module source; '+''.join(f'import leaf{i}; ' for i in range(17))+
                'pub domain Byte=0..255; pub run(edit input:Bytes)->Byte {return Byte(0);}')
            _,saved=self.capture(entry)
        parsed=saved['parsed'];parts=[]
        for part in parsed.count_authority:
            if part.module=='source':aliases=(('next','leaf0'),)
            else:
                i=int(part.module[4:]);aliases=(('next',f'leaf{i+1}'),) if i<16 else ()
            parts.append(replace(part,aliases=aliases))
        parsed.count_authority=tuple(parts)
        with self.assertRaises(Diagnostic) as error:
            Checked('',parsed=parsed,source_profile=saved['profile'])
        self.assertEqual(error.exception.code,'S_VIEW')

    def test_new_record_table_cannot_be_omitted_from_Linked_inventory(self):
        with self.project() as (_,entry):_,saved=self.capture(entry)
        altered=deepcopy(saved['parsed'])
        altered.records['types.Hidden']=RecordType('types.Hidden',(('value','types.Byte'),))
        with self.assertRaises(Diagnostic) as error:
            Checked('',parsed=altered,source_profile=saved['profile'])
        self.assertEqual(error.exception.code,'S_RESOURCE')

    def test_complete_Linked_metadata_is_rechecked_without_count_marker(self):
        with self.project() as (_,entry):value,saved=self.capture(entry)
        self.assertFalse(any(n.kind=='for' for fn in value.functions.values()
                             for n in nodes(fn.body)))
        rerun=Checked('',parsed=deepcopy(saved['parsed']),source_profile=saved['profile'])
        self.assertEqual(rerun.api('twice'),value.api('twice'))


if __name__=='__main__':unittest.main()
