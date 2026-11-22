"""Byte-view authority across reachable modules in the native Surface frontend."""
from contextlib import contextmanager
from copy import deepcopy
from pathlib import Path
import json
import shutil
import subprocess
import tempfile
import unittest

from benchmarks.build import lake_for
from surface.tests.native import Diagnostic, Provider, export, load, request

ROOT=Path(__file__).resolve().parents[3]
HERE=ROOT/'surface/tests/libraries/byte-module-dag'
PROVIDER_SOURCE=ROOT/'core/std/byte_order.vive'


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
            if family=='sibling':
                # The adopted comparison facade carries private provider
                # prototypes, so the composed graph checks against the
                # genuine byte-order provider.
                run=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',
                    str(ROOT/'core/std/byte_order.vive')],capture_output=True,text=True,timeout=120)
                self.assertEqual(run.returncode,0,run.stdout+run.stderr)
                snapshot=subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',
                    str(ROOT/'core/std/byte_order.vive')],capture_output=True,text=True,timeout=120)
                self.assertEqual(snapshot.returncode,0,snapshot.stdout+snapshot.stderr)
                import json as _json
                from surface.tests.native import Provider as _Provider
                provider=_Provider.for_source(ROOT/'core/std/byte_order.vive',
                    _json.loads(snapshot.stdout)['interface'],output_directory=root)
                yield root,entry,provider
                return
            yield root,entry

    def sibling_provider(self,root):
        run=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',
            str(ROOT/'core/std/byte_order.vive')],capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,0,run.stdout+run.stderr)
        snapshot=subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',
            str(ROOT/'core/std/byte_order.vive')],capture_output=True,text=True,timeout=120)
        self.assertEqual(snapshot.returncode,0,snapshot.stdout+snapshot.stderr)
        import json as _json
        from surface.tests.native import Provider as _Provider
        return _Provider.for_source(ROOT/'core/std/byte_order.vive',
            _json.loads(snapshot.stdout)['interface'],output_directory=root)

    def test_sibling_diamond_domains_and_both_emission_routes(self):
        for family,entries in [('sibling',['paint_put','flip','read']),('diamond',['twice','once','read'])]:
            with self.project(family) as packed:
                _,entry = packed[:2] if family=='diamond' else packed[:2]
                library = None if family=='diamond' else packed[2]
                checked=load(entry) if family=='diamond' else load(entry,library)
                self.assertEqual(set(checked.api()['functions']),set(entries))
                self.assertNotIn('types.Unused',checked.api('read')['domains'])
                for name in entries:
                    for calls in ('inline','shared'):
                        text,mapping=export(checked,name,calls=calls)
                        self.assertTrue(text);self.assertTrue(mapping)

    def test_all_unselected_excluded_declarations_are_checked(self):
        additions=[
            'unused()->Byte;',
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
        with self.project('sibling') as (root,entry,_provider):
            entry.write_text('module sibling; import std.bytes as b; import std.be as be; '
                'pub scalar()->be.Word {return be.Word(1);}')
            with self.assertRaises(Diagnostic):load(entry,self.sibling_provider(root))
        with self.project('sibling') as (root,entry,_provider):
            entry.write_text(entry.read_text().replace('be.Width(2)','be.Byte(2)'))
            with self.assertRaises(Diagnostic) as error:load(entry,self.sibling_provider(root))
            self.assertEqual(error.exception.code,'S_VISIBILITY')

    def test_loader_cycle_missing_dependency_and_forwarding_refusals(self):
        for variant in ['cycle','missing','forwarding']:
            with self.subTest(variant=variant),self.project('sibling') as (root,entry,_provider):
                if variant=='cycle':
                    path=root/'std/be.vive';path.write_text(path.read_text().replace('module std.be;','module std.be; import sibling;'))
                elif variant=='missing':(root/'std/be.vive').unlink()
                else:entry.write_text(entry.read_text()+'\npub alias=be.read(width:2);\n')
                with self.assertRaises(Diagnostic):load(entry,self.sibling_provider(root))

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


class ProviderLeafGraphs(unittest.TestCase):
    """The byteProviderLeafDAG profile: one import-free provider-owning library
    with private, explicitly typed, nongeneric readonly-Bytes prototypes, every
    other function on ordinary Source bodies, and a public incoming builtin
    Bytes root on both the library and the entry. The adopted comparison facade
    (Comparison/Ordering sums, byte_equal/byte_compare prototypes, equal/compare
    members over fill/reverse Source bodies) is vendored verbatim as the temp
    std/bytes.vive; the provider is the checked byte-order Core snapshot."""

    ADOPTED_FACADE='''module std.bytes;
pub domain Count=0..18446744073709551615;
pub domain Byte=0..255;

pub fill(edit input:Bytes,value:Byte)->Count {
  n:=Count(input.len);
  for i in 0..n {input[i]=value;}
  return n;
}

pub reverse(edit input:Bytes)->Count {
  n:=Count(input.len);
  first:Count:=0;
  last:=n;
  while first<last {
    last=last-1;
    if first<last {
      saved:=Byte(input[first]);
      input[first]=Byte(input[last]);
      input[last]=saved;
    }
    first=first+1;
  }
  return n;
}

pub sum Comparison { Ok(Bool), Err }
pub sum Ordering { Ok(Count), Err }
byte_equal(view left:Bytes,view right:Bytes)->Comparison;
byte_compare(view left:Bytes,view right:Bytes)->Ordering;

pub equal(view a:Bytes,view b:Bytes)->Bool {
  match byte_equal(a,b) {
    Err => { return false; }
    Ok(found) => { return found; }
  }
}

pub compare(view a:Bytes,view b:Bytes)->Count {
  match byte_compare(a,b) {
    Err => { return 9; }
    Ok(code) => { return code; }
  }
}
'''

    CLIENT=('module client;\n'
            'import std.bytes as b;\n'
            'pub run(edit input:Bytes)->Bool {input[0]=65;return b.equal(input,input);}\n')

    MIDDLE=('module middle;\n'
            'import std.bytes as b;\n'
            'pub eq(view a:Bytes,view b:Bytes)->Bool {return b.equal(a,b);}\n'
            'pub cmp(view a:Bytes,view b:Bytes)->b.Count {return b.compare(a,b);}\n')

    AUX=('module aux;\n'
         'pub domain Tag=0..3;\n'
         'pub tag()->Tag {return Tag(1);}\n')

    def core_admits(self,path):
        run=subprocess.run([lake_for(ROOT/'core',None),'-d',ROOT/'core','env',
                            str(ROOT/'core/.lake/build/bin/vive'),'check',str(path)],
                           capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,0,f'actual Core exit {run.returncode}\n{run.stdout}{run.stderr}')

    def admits_both_routes(self,checked,entry='run'):
        for calls in ('inline','shared'):
            text,mapping=export(checked,entry,calls=calls)
            self.assertTrue(text);self.assertTrue(mapping)
            target=Path(checked.fields['path']).parent/(entry+'-'+calls+'-core.vive')
            target.write_text(text)
            self.core_admits(target)

    def interface(self):
        run=subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',str(PROVIDER_SOURCE)],
                           capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,0,f'provider snapshot exit {run.returncode}\n{run.stdout}{run.stderr}')
        return json.loads(run.stdout)['interface']

    def provider(self,directory,interface=None):
        run=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',str(PROVIDER_SOURCE)],
                           capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,0,f'provider check exit {run.returncode}\n{run.stdout}{run.stderr}')
        return Provider.for_source(PROVIDER_SOURCE,self.interface() if interface is None else interface,
                                   output_directory=directory)

    @contextmanager
    def project(self,client=None,files=None,facade=None,interface=None):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'std').mkdir()
            (root/'std/bytes.vive').write_text(self.ADOPTED_FACADE if facade is None else facade)
            shutil.copy2(ROOT/'surface/std/be.vive',root/'std/be.vive')
            for name,text in (files or {}).items():(root/name).write_text(text)
            entry=root/'client.vive';entry.write_text(self.CLIENT if client is None else client)
            yield root,entry,self.provider(root,interface)

    def refused(self,code,message=None,**project):
        with self.project(**project) as (_,entry,library):
            with self.assertRaises(Diagnostic) as caught:load(entry,library)
        self.assertEqual(caught.exception.code,code)
        if message is not None:self.assertIn(message,caught.exception.message)
        return caught.exception

    def test_sibling_client_uses_the_comparison_facade_in_both_routes(self):
        client='''module sibling;
import std.bytes as b;
import std.be as be;
pub paint_put(edit input:Bytes,value:be.Word)->Result[be.Width,be.Error] {
  painted:=b.fill(input,b.Byte(170));return be.write(input,be.Width(2),value);
}
pub flip(edit input:Bytes)->b.Count {return b.reverse(input);}
pub read(view input:Bytes)->Result[be.Word,be.Error] {return be.read(input,be.Width(2));}
pub same(view left:Bytes,view right:Bytes)->Bool {return b.equal(left,right);}
pub order(view left:Bytes,view right:Bytes)->b.Count {return b.compare(left,right);}
'''
        with self.project(client) as (_,entry,library):
            checked=load(entry,library)
            self.assertEqual(set(checked.api()['functions']),{'paint_put','flip','read','same','order'})
            self.admits_both_routes(checked,'paint_put')

    def test_direct_and_transitive_wrappers_share_one_provider_leaf(self):
        direct=('module client;\nimport std.bytes as b;\nimport middle as m;\n'
                'pub run(edit input:Bytes)->Bool {input[0]=65;return b.equal(input,input);}\n'
                'pub rank(view left:Bytes,view right:Bytes)->b.Count {return b.compare(left,right);}\n'
                'pub via(view a:Bytes,view b:Bytes)->Bool {return m.eq(a,b);}\n')
        transitive='module client;\nimport middle as m;\npub run(edit input:Bytes)->Bool {input[0]=65;return m.eq(input,input);}\n'
        for label,client,exposed in [('direct',direct,{'run','rank','via'}),('transitive',transitive,{'run'})]:
            with self.subTest(wrapper=label),self.project(client,files={'middle.vive':self.MIDDLE}) as (_,entry,library):
                checked=load(entry,library)
                self.assertEqual(set(checked.api()['functions']),exposed)
                self.admits_both_routes(checked)

    def test_domain_only_dependency_requires_no_byte_api(self):
        client=('module client;\nimport std.bytes as b;\nimport aux as a;\n'
                'pub run(edit input:Bytes)->a.Tag {input[0]=65;'
                'if b.equal(input,input) {return a.tag();} return a.Tag(0);}\n')
        with self.project(client,files={'aux.vive':self.AUX}) as (_,entry,library):
            checked=load(entry,library)
            self.assertEqual(set(checked.api()['functions']),{'run'})
            self.admits_both_routes(checked)

    def test_count_bearing_and_count_free_clients_admit_both_routes(self):
        bearing=('module client;\nimport std.bytes as b;\n'
                 'pub run(edit input:Bytes)->b.Count '
                 '{filled:=b.fill(input,b.Byte(7));return filled+b.Count(input.len);}\n')
        free='module client;\nimport std.bytes as b;\npub run(edit input:Bytes)->Bool {input[0]=65;return b.equal(input,input);}\n'
        for label,client in [('count-bearing',bearing),('count-free',free)]:
            with self.subTest(client=label),self.project(client) as (_,entry,library):
                checked=load(entry,library)
                self.assertEqual(set(checked.api()['functions']),{'run'})
                self.admits_both_routes(checked)

    def test_second_provider_owning_unit_is_refused(self):
        aux=('module aux;\n'
             'pub domain Count=0..18446744073709551615;\n'
             'pub sum Ordering { Ok(Count), Err }\n'
             'byte_compare(view left:Bytes,view right:Bytes)->Ordering;\n'
             'pub cmp(view a:Bytes,view b:Bytes)->Count {\n'
             '  match byte_compare(a,b) { Err => { return 9; } Ok(code) => { return code; } }\n'
             '}\n')
        client=('module client;\nimport std.bytes as b;\nimport aux as a;\n'
                'pub run(edit input:Bytes)->Bool {input[0]=65;'
                'return b.equal(input,input)&&a.cmp(input,input)==9;}\n')
        self.refused('S_VIEW','two-module',client=client,files={'aux.vive':aux})

    def test_provider_owning_unit_may_not_import(self):
        facade=self.ADOPTED_FACADE.replace('module std.bytes;','module std.bytes;\nimport std.aux;',1)
        self.refused('S_VIEW','two-module',facade=facade,
                     files={'std/aux.vive':'module std.aux;\npub domain Tag=0..3;\n'})

    def test_editable_prototype_is_refused_by_the_readonly_provider(self):
        facade=self.ADOPTED_FACADE.replace('byte_equal(view left:Bytes','byte_equal(edit left:Bytes',1)
        self.refused('S_LIBRARY',"'left' requires bytes, got mutbytes",facade=facade)

    def test_prototype_without_builtin_bytes_roots_is_refused(self):
        # A locally declared domain named Bytes stays an ordinary nominal value,
        # so the byte prototypes lose their builtin Bytes roots and the graph no
        # longer qualifies for the provider-leaf profile.
        facade=self.ADOPTED_FACADE.replace('pub domain Byte=0..255;','pub domain Byte=0..255;\npub domain Bytes=0..255;',1)
        self.refused('S_VIEW','two-module',facade=facade)

    def test_public_prototype_is_refused(self):
        facade=self.ADOPTED_FACADE.replace('byte_equal(view left:Bytes','pub byte_equal(view left:Bytes',1)
        self.refused('S_LIBRARY','must remain private',facade=facade)

    def test_prototype_only_library_authority_is_refused(self):
        facade='''module std.bytes;
pub domain Count=0..18446744073709551615;
pub domain Byte=0..255;

pub sum Comparison { Ok(Bool), Err }
pub sum Ordering { Ok(Count), Err }
byte_equal(view left:Bytes,view right:Bytes)->Comparison;
byte_compare(view left:Bytes,view right:Bytes)->Ordering;

pub marker()->Byte {return Byte(1);}
'''
        client='module client;\nimport std.bytes as b;\npub run(edit input:Bytes)->b.Byte {input[0]=65;return b.marker();}\n'
        self.refused('S_VIEW','two-module',client=client,facade=facade)

    @staticmethod
    def with_resource(interface):
        data=deepcopy(interface)
        data['nominals']=[*data.get('nominals',[]),
            dict(name='Lease',params=[],hostOwned=False,resource=True,constructible=False,anchor=None,fields=[])]
        def formal(name,ty,occupancy):
            return dict(name=name,ty=ty,loanFrom=None,**dict(zip(('entry','ok','err'),occupancy)))
        data['procedures'].append(dict(name='finish',params=[],keyParams=[],orderParams=[],formals=[
            formal('owner',{'kind':'nominal','name':'Lease','arguments':[]},(True,False,False)),
            formal('done',{'kind':'word'},(False,True,True))]))
        return data

    @staticmethod
    def with_host(interface):
        data=deepcopy(interface)
        data['nominals']=[*data.get('nominals',[]),
            dict(name='Order',params=[],hostView=True,hostOwned=False,fields=[],constructible=True,anchor=None)]
        return data

    def test_excluded_graph_features_refuse_the_leaf_profile(self):
        resource=('module client;\nimport std.bytes as b;\n'
                  'pub domain Done=0..0;\npub domain Close=0..1;\n'
                  'resource Lease using finish;\n'
                  'finish(take owner:Lease)->Result[Done,Close];\n'
                  'pub run(edit input:Bytes)->Bool {input[0]=65;return b.equal(input,input);}\n')
        host=self.CLIENT+'pub probe(view order:host Order)->Bool {return true;}\n'
        words=self.CLIENT+'pub keep(view w:Words)->Count {return Count(w.len);}\n'
        forwarding=('module client;\nimport std.bytes as b;\nimport std.be as be;\n'
                    'pub alias=be.read(width:2);\n'
                    'pub run(edit input:Bytes)->Bool {input[0]=65;return b.equal(input,input);}\n')
        escaping=self.CLIENT+'pub leak(view input:Bytes)->Bytes {return input;}\n'
        for label,client,kwargs in [
                ('record',self.CLIENT+'record Blob {value:Byte;}\n',{}),
                ('resource',resource,{'interface':self.with_resource(self.interface())}),
                ('host carrier',host,{'interface':self.with_host(self.interface())}),
                ('Words carrier',words,{}),
                ('forwarding declaration',forwarding,{}),
                ('escaping Bytes',escaping,{})]:
            with self.subTest(feature=label):self.refused('S_VIEW',client=client,**kwargs)

    def test_missing_provider_refuses_the_private_prototypes(self):
        with self.project() as (_,entry,_):
            with self.assertRaises(Diagnostic) as caught:load(entry)
        self.assertEqual(caught.exception.code,'S_LIBRARY')
        self.assertIn('provider',caught.exception.message)


    def test_entirely_count_free_graph_admits_the_leaf_profile(self):
        client='module client; import std.bytes as b;\n' \
               'pub twin(view input:Bytes)->Bool {return b.equal(input,input);}'
        with self.project(client=client) as (root,entry,library):
            checked=load(entry,library)
            self.assertEqual(set(checked.api()['functions']),{'twin'})
            for mode in ('inline','shared'):
                core,mapping=export(checked,'twin',calls=mode)
                self.assertTrue(mapping)
                target=root/('twin-'+mode+'.vive');target.write_text(core)
                self.core_admits(target)

    def test_malformed_prototype_header_refuses(self):
        with self.project() as (root,entry,library):
            path=root/'std/bytes.vive'
            path.write_text(path.read_text().replace(
                'byte_equal(view left:Bytes,view right:Bytes)->Comparison;',
                'byte_equal(view left:Bytes)->Comparison;'))
            with self.assertRaises(Diagnostic) as caught:load(entry,library)
            self.assertIn(caught.exception.code,('S_ARITY','S_LIBRARY'))

    def test_equal_and_compare_exports_admit_in_both_routes(self):
        client='module client; import std.bytes as b;\n' \
               'pub same(view left:Bytes,view right:Bytes)->Bool {return b.equal(left,right);}\n' \
               'pub order(view left:Bytes,view right:Bytes)->b.Count {return b.compare(left,right);}'
        with self.project(client=client) as (root,entry,library):
            checked=load(entry,library)
            self.assertEqual(set(checked.api()['functions']),{'same','order'})
            for name in ('same','order'):
                for mode in ('inline','shared'):
                    core,mapping=export(checked,name,calls=mode)
                    self.assertTrue(mapping)
                    self.assertIn(('byte_equal' if name=='same' else 'byte_compare'),core)
                    target=root/(name+'-'+mode+'.vive');target.write_text(core)
                    self.core_admits(target)

    def test_wrong_prototype_formal_name_is_refused(self):
        facade=self.ADOPTED_FACADE.replace('byte_equal(view left:Bytes','byte_equal(view x:Bytes',1)
        self.refused('S_LIBRARY',"unexpected or duplicate parameter 'x'",facade=facade)


if __name__=='__main__':unittest.main()
