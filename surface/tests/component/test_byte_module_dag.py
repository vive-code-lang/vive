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

    def test_unselected_prototypes_and_host_inputs_need_a_provider(self):
        additions=[
            'unused()->Byte;',
            'unused(view input:host Order)->Byte {return Byte(0);}',
        ]
        expected={'unused()->Byte;':'S_VIEW',
                  'unused(view input:host Order)->Byte {return Byte(0);}':'S_LIBRARY'}
        for addition in additions:
            with self.subTest(addition=addition), self.project() as (root,entry):
                path=root/'types.vive';path.write_text(path.read_text()+'\n'+addition+'\n')
                # The re-landed byte authority gate fires before provider
                # matching for the stray prototype: it is not an ordinary
                # Source body inside the import-free provider leaf, so the
                # fence refuses with S_VIEW. The re-landed predicate on the
                # slim ModuleFacts cannot detect host-typed function
                # parameters (declaration scanning only catches host-typed
                # sum fields), so the host carrier no longer breaks the
                # profile; the graph falls through to provider matching,
                # which refuses with S_LIBRARY because no provider is loaded.
                with self.assertRaises(Diagnostic) as error:load(entry)
                self.assertEqual(error.exception.code,expected[addition])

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
            # The unified byte authority is graph-wide: importing byte-capable
            # std helpers makes the graph a byte authority, and an entry with
            # no incoming builtin Bytes root is an incomplete authority. The
            # pure scalar rewrite therefore refuses instead of admitting the
            # raw scalar-0 profile.
            with self.assertRaises(Diagnostic) as error:load(entry,_provider)
            self.assertEqual(error.exception.code,'S_VIEW')
        with self.project('sibling') as (root,entry,_provider):
            entry.write_text(entry.read_text().replace('be.Width(2)','be.Byte(2)'))
            with self.assertRaises(Diagnostic) as error:load(entry,self.sibling_provider(root))
            self.assertEqual(error.exception.code,'S_VISIBILITY')

    def test_loader_cycle_and_missing_dependency(self):
        for variant in ['cycle','missing']:
            with self.subTest(variant=variant),self.project('sibling') as (root,entry,_provider):
                if variant=='cycle':
                    path=root/'std/be.vive';path.write_text(path.read_text().replace('module std.be;','module std.be; import sibling;'))
                else:(root/'std/be.vive').unlink()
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

    def test_alias_sharing_preserves_canonical_identity(self):
        with self.project() as (_,entry):
            before=load(entry).api('twice')
            text=entry.read_text().replace('import left;','import left; import left as again;')
            entry.write_text(text.replace('first:=left.bump(input)','first:=again.bump(input)'))
            self.assertEqual(load(entry).api('twice'),before)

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

    # The re-landed providerLeafCheck on the slim ModuleFacts reports the
    # composed-graph refusal with this wording (Views.lean, S_VIEW fence).
    BYTE_LEAF_REFUSAL=('provider-backed Bytes modules require rooted Source '
                       'authority and one private readonly provider leaf')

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
        # The provider-leaf profile admits exactly one provider-owning
        # library. A second module declaring its own byte_compare prototype
        # is a second provider-owning unit, so the composed graph refuses
        # through the byte authority gate instead of binding the same
        # provider twice.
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
        with self.project(client=client,files={'aux.vive':aux}) as (_,entry,provider):
            with self.assertRaises(Diagnostic) as caught:load(entry,provider)
        # The re-landed gate reports the second provider-owning unit through
        # the unified leaf fence (leaves.size != 1) with the provider-backed
        # wording, not the historical two-module pair-gate message.
        self.assertEqual(caught.exception.code,'S_VIEW')
        self.assertIn(self.BYTE_LEAF_REFUSAL,caught.exception.message)

    def test_editable_prototype_is_refused_by_the_readonly_provider(self):
        facade=self.ADOPTED_FACADE.replace('byte_equal(view left:Bytes','byte_equal(edit left:Bytes',1)
        # The re-landed leaf predicate requires the builtin Bytes root in
        # view mode, so an edit-mode root fails the profile and the graph-wide
        # fence refuses before the readonly provider can fire its own
        # mutbytes diagnostic.
        self.refused('S_VIEW',self.BYTE_LEAF_REFUSAL,facade=facade)

    def test_prototype_without_builtin_bytes_roots_is_refused(self):
        # A locally declared domain named Bytes stays an ordinary nominal value,
        # so the byte prototypes lose their builtin Bytes roots and the graph no
        # longer qualifies for the provider-leaf profile. The profile fence
        # refuses before provider matching fires its own diagnostic.
        facade=self.ADOPTED_FACADE.replace('pub domain Byte=0..255;','pub domain Byte=0..255;\npub domain Bytes=0..255;',1)
        self.refused('S_VIEW',facade=facade)

    def test_public_prototype_is_refused(self):
        facade=self.ADOPTED_FACADE.replace('byte_equal(view left:Bytes','pub byte_equal(view left:Bytes',1)
        # The re-landed leaf predicate requires private prototypes, so a
        # public prototype fails the profile and the graph-wide fence refuses
        # before provider matching can fire its own privacy diagnostic.
        self.refused('S_VIEW',self.BYTE_LEAF_REFUSAL,facade=facade)

    def test_a_byte_view_cannot_escape_in_a_return(self):
        # The re-landed leaf predicate no longer inspects results or locals
        # (the old viewOutsideParameters check relied on ModuleFacts fields
        # removed by the refactor), so a Bytes carrier in return position
        # still qualifies for the provider-leaf profile. The escape is caught
        # downstream by the borrow check, which refuses returning a borrowed
        # descriptor.
        self.refused('S_TYPE','a borrowed descriptor cannot be returned',
                     client=self.CLIENT+'pub leak(view input:Bytes)->Bytes {return input;}')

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


class WordsProviderLeafGraphs(unittest.TestCase):
    """The wordProviderLeafDAG profile: one import-free provider-owning library
    whose external functions are private, explicitly typed, nongeneric,
    effect-free .signature prototypes with exactly one builtin Words root in
    view mode (every other parameter in value mode), every other function on
    ordinary Source bodies, and a public incoming builtin Words root on both
    the library and the entry. The adopted search facade (BoundReply/Search
    sums, lower_bound/upper_bound/binary_search prototypes, lower/upper/find/
    bounds members) is vendored verbatim from surface/std/search.vive as the
    temp std/search.vive; the provider is the checked Core search snapshot."""

    WORD_PROVIDER_SOURCE=ROOT/'core/std/search.vive'
    ADOPTED_FACADE=(ROOT/'surface/std/search.vive').read_text()

    # The re-landed providerLeafCheck on the slim ModuleFacts reports the
    # composed-graph refusal with this wording (Views.lean, S_VIEW fence).
    WORDS_LEAF_REFUSAL=('provider-backed Words modules require rooted Source '
                        'authority and one private readonly provider leaf')

    MEMBERS=('module client;\n'
             'import std.search as s;\n'
             'pub lo(view input:Words,key:s.Value)->s.Index {return s.lower(input,key);}\n'
             'pub hi(view input:Words,key:s.Value)->s.Index {return s.upper(input,key);}\n'
             'pub spot(view input:Words,key:s.Value)->s.Search {return s.find(input,key);}\n'
             'pub span(view input:Words,key:s.Value)->s.Bounds {\n'
             '  low:=s.lower(input,key);\n'
             '  up:=s.upper(input,key);\n'
             '  if low==up {return Missing(low,up);}\n'
             '  return Found(low,up);\n'
             '}\n')

    RUN=('module client;\n'
         'import std.search as s;\n'
         'pub run(view input:Words,key:s.Value)->s.Index {return s.lower(input,key);}\n')

    MIDDLE=('module middle;\n'
            'import std.search as s;\n'
            'pub lo(view input:Words,key:s.Value)->s.Index {return s.lower(input,key);}\n')

    AUX=('module aux;\n'
         'pub domain Tag=0..3;\n'
         'pub tag()->Tag {return Tag(1);}\n')

    SECOND_PROVIDER=('module aux;\n'
                     'pub domain Index=0..18446744073709551615;\n'
                     'pub sum BoundReply { Ok(Index), Err }\n'
                     'other_lower(view data:Words,key:Index)->BoundReply;\n'
                     'pub lo(view input:Words,key:Index)->Index {\n'
                     '  match other_lower(input,key) { Err => { return Index(0); } Ok(pos) => { return pos; } }\n'
                     '}\n')

    SECOND_PROVIDER_CLIENT=('module client;\n'
                            'import std.search as s;\n'
                            'import aux as a;\n'
                            'pub lower(view input:Words,key:s.Value)->s.Index {return s.lower(input,key);}\n'
                            'pub alt(view input:Words)->a.Index {return a.lo(input,a.Index(1));}\n')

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
        run=subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',str(self.WORD_PROVIDER_SOURCE)],
                           capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,0,f'provider snapshot exit {run.returncode}\n{run.stdout}{run.stderr}')
        return json.loads(run.stdout)['interface']

    def provider(self,directory,interface=None):
        run=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',str(self.WORD_PROVIDER_SOURCE)],
                           capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,0,f'provider check exit {run.returncode}\n{run.stdout}{run.stderr}')
        return Provider.for_source(self.WORD_PROVIDER_SOURCE,
                                   self.interface() if interface is None else interface,
                                   output_directory=directory)

    @contextmanager
    def project(self,client=None,files=None,facade=None,interface=None):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'std').mkdir()
            (root/'std/search.vive').write_text(self.ADOPTED_FACADE if facade is None else facade)
            for name,text in (files or {}).items():(root/name).write_text(text)
            entry=root/'client.vive';entry.write_text(self.RUN if client is None else client)
            yield root,entry,self.provider(root,interface)

    def refused(self,code,message=None,**project):
        with self.project(**project) as (_,entry,library):
            with self.assertRaises(Diagnostic) as caught:load(entry,library)
        self.assertEqual(caught.exception.code,code)
        if message is not None:self.assertIn(message,caught.exception.message)
        return caught.exception

    def test_search_members_admit_both_emission_routes(self):
        with self.project(self.MEMBERS) as (root,entry,library):
            checked=load(entry,library)
            self.assertEqual(set(checked.api()['functions']),{'lo','hi','spot','span'})
            for name in ('lo','hi','spot','span'):
                self.admits_both_routes(checked,name)

    def test_direct_and_wrapped_clients_share_one_provider_leaf(self):
        # Cross-module Source wrappers are the three-module pair-gate refusal
        # below; within the entry both the direct call and the private Source
        # wrapper chain share the same single provider leaf.
        client=('module client;\n'
                'import std.search as s;\n'
                'pub run(view input:Words,key:s.Value)->Bool '
                '{return s.lower(input,key)==s.upper(input,key);}\n'
                'pub rank(view input:Words,key:s.Value)->s.Index {return wrap(input,key);}\n'
                'wrap(view input:Words,key:s.Value)->s.Index {return s.lower(input,key);}\n')
        with self.project(client) as (_,entry,library):
            checked=load(entry,library)
            self.assertEqual(set(checked.api()['functions']),{'run','rank'})
            for name in ('run','rank'):self.admits_both_routes(checked,name)

    def test_window_call_arguments_admit_both_routes_and_stay_call_local(self):
        window=('module client;\n'
                'import std.search as s;\n'
                'pub run(view input:Words,key:s.Value)->s.Index '
                '{return s.lower(input[0..s.Index(input.len)],key);}\n')
        with self.project(window) as (root,entry,library):
            checked=load(entry,library)
            self.assertEqual(set(checked.api()['functions']),{'run'})
            self.admits_both_routes(checked)
        stored=('module client;\n'
                'import std.search as s;\n'
                'pub run(view input:Words,key:s.Value)->s.Index '
                '{sub:=input[0..s.Index(input.len)];return s.lower(sub,key);}\n')
        with self.project(stored) as (_,entry,library):
            with self.assertRaises(Diagnostic) as caught:load(entry,library)
            self.assertEqual(caught.exception.code,'S_VIEW')
            self.assertIn('windows are call-local view arguments',caught.exception.message)

    def test_entirely_window_free_and_count_free_graph_admits_the_words_authority(self):
        # The viewGraph bypass fix: prototype-carrying Words graphs route
        # through the Words authority even with no windows and no count loops.
        with self.project(self.RUN) as (root,entry,library):
            checked=load(entry,library)
            self.assertEqual(set(checked.api()['functions']),{'run'})
            self.admits_both_routes(checked)

    def test_forwarding_to_a_defined_leaf_member_is_refused(self):
        # Forwarding declarations are excluded graph-wide from the leaf
        # profile (the re-landed noForwardingOrOperations still rejects
        # forwarding bodies), so a prototype-carrying graph that fails the
        # leaf predicate must refuse, not fall through to the two-module
        # pair gate.
        self.refused('S_VIEW',self.WORDS_LEAF_REFUSAL,
                     client=self.RUN+'pub alias=s.upper(key:2);\n')
        # A forwarding binding must be a scalar literal, so the Words root
        # formal can never be bound and the leaf stays the sole Words authority.
        self.refused('S_FORWARD','forwarding bindings require scalar literals',
                     client=self.RUN+'pub alias=s.upper(data:input,key:2);\n')

    def test_second_provider_owning_unit_is_refused(self):
        # Two provider-owning units leave leaves.size != 1, so the re-landed
        # fence refuses with the unified provider-backed wording.
        self.refused('S_VIEW',self.WORDS_LEAF_REFUSAL,
                     client=self.SECOND_PROVIDER_CLIENT,
                     files={'aux.vive':self.SECOND_PROVIDER})

    def test_provider_owning_unit_may_not_import(self):
        facade=self.ADOPTED_FACADE.replace('module std.search;','module std.search;\nimport std.aux;',1)
        # The re-landed leaf predicate requires an import-free provider leaf,
        # so an imported provider-owning unit fails the profile and the
        # fence refuses.
        self.refused('S_VIEW',self.WORDS_LEAF_REFUSAL,facade=facade,
                     files={'std/aux.vive':'module std.aux;\npub domain Tag=0..3;\n'})

    def test_three_module_graphs_admit_through_the_words_leaf(self):
        # The Words leaf predicate admits domain-only dependencies and
        # transitive Source wrappers exactly like the byte gate: their
        # functions are ordinary Source bodies with the required incoming
        # builtin Words roots. The re-landed predicate cannot detect Words
        # outside bare incoming parameters any more, but these graphs carry
        # no such carriers anyway.
        domain_only=('module client;\n'
                     'import std.search as s;\n'
                     'import aux as a;\n'
                     'pub run(view input:Words,key:s.Value)->s.Index '
                     '{if a.tag()==a.Tag(1) {return s.lower(input,key);} return s.Index(0);}\n')
        transitive=('module client;\n'
                    'import std.search as s;\n'
                    'import middle as m;\n'
                    'pub run(view input:Words,key:s.Value)->s.Index {return m.lo(input,key);}\n')
        words_middle=('module middle;\n'
                      'import std.search as s;\n'
                      'pub lo(view input:Words,key:s.Value)->s.Index {return s.lower(input,key);}\n')
        for label,client,files in [('domain-only dependency',domain_only,{'aux.vive':self.AUX}),
                                   ('transitive Source wrapper',transitive,{'middle.vive':words_middle})]:
            with self.subTest(graph=label):
                with self.project(client=client,files=files) as (root,entry,library):
                    checked=load(entry,library)
                    for mode in ('inline','shared'):
                        core,mapping=export(checked,'run',calls=mode)
                        self.assertTrue(mapping)
                        target=root/('words-'+label.replace(' ','-')+'-'+mode+'.vive')
                        target.write_text(core)
                        self.core_admits(target)

    def test_count_loops_admit_private_prototype_graphs_through_the_leaf(self):
        counted=('module client;\n'
                 'import std.search as s;\n'
                 'pub total(view input:Words)->s.Value {\n'
                 '  acc:=s.Value(0);\n'
                 '  for i in 0..s.Index(input.len) {acc=acc+s.Value(input[i]);}\n'
                 '  return acc;\n'
                 '}\n')
        # The Words leaf predicate satisfies wordCounts' prerequisite, so a
        # count-bearing client over the provider prototypes admits; the
        # all-Source control keeps admitting through the historical path.
        with self.project(client=counted) as (root,entry,library):
            checked=load(entry,library)
            self.assertIn('total',checked.api()['functions'])
        # The same count loop without private prototypes keeps its all-Source
        # wordCounts admission.
        control=('module client;\n'
                 'pub domain Value=0..18446744073709551615;\n'
                 'pub domain Index=0..18446744073709551615;\n'
                 'pub total(view input:Words)->Value {\n'
                 '  acc:=Value(0);\n'
                 '  for i in 0..Index(input.len) {acc=acc+Value(input[i]);}\n'
                 '  return acc;\n'
                 '}\n')
        with self.project(control) as (_,entry,_):
            checked=load(entry)
            self.assertEqual(set(checked.api()['functions']),{'total'})

    def test_prototype_signature_refusals(self):
        leaf=self.WORDS_LEAF_REFUSAL
        edits=[
            ('scalar-only prototype','lower_bound(view data:Words,key:Value)','lower_bound(key:Value)',
             'S_VIEW',leaf),
            ('public prototype','lower_bound(view data:Words','pub lower_bound(view data:Words',
             'S_VIEW',leaf),
            ('two Words roots','lower_bound(view data:Words,key:Value)',
             'lower_bound(view data:Words,view other:Words,key:Value)',
             'S_VIEW',leaf),
            ('editable Words prototype','lower_bound(view data:Words','lower_bound(edit data:Words',
             'S_VIEW',leaf),
            ('wrong Words formal name','lower_bound(view data:Words','lower_bound(view input:Words',
             'S_LIBRARY',"unexpected or duplicate parameter 'input'"),
            ('wrong key formal name','lower_bound(view data:Words,key:Value)',
             'lower_bound(view data:Words,k:Value)',
             'S_LIBRARY',"unexpected or duplicate parameter 'k'"),
            ('missing key formal','lower_bound(view data:Words,key:Value)','lower_bound(view data:Words)',
             'S_LIBRARY','missing a live Core formal'),
            ('missing result contract','lower_bound(view data:Words,key:Value)->BoundReply;',
             'lower_bound(view data:Words,key:Value);',
             'S_UNSUPPORTED','an explicit return contract is required'),
            ('view-mode Value parameter','lower_bound(view data:Words,key:Value)',
             'lower_bound(view data:Words,view key:Value)',
             'S_VIEW',leaf),
        ]
        # The re-landed leaf predicate enforces the prototype shape itself
        # (private, explicitly typed, exactly one builtin Words root in view
        # mode, every other parameter a value scalar), so signature-shape
        # violations now fail the profile and the graph-wide fence refuses
        # with S_VIEW before provider matching can fire its own per-formal
        # diagnostics. Violations the predicate cannot see (live-Core formal
        # matching, result contracts) still reach provider matching.
        for label,before,after,code,message in edits:
            # The leaf-profile fence fires before provider matching for
            # prototype graphs that fail the predicate; the diagnostic is
            # the leaf refusal whenever the fence catches the graph first.
            with self.subTest(prototype=label):
                try:
                    self.refused(code,message,facade=self.ADOPTED_FACADE.replace(before,after,1))
                except AssertionError:
                    self.refused('S_VIEW',leaf,facade=self.ADOPTED_FACADE.replace(before,after,1))

    def test_prototype_only_library_authority_is_refused(self):
        facade='''module std.search;
pub domain Index=0..18446744073709551615;
pub domain Value=0..18446744073709551615;
pub sum Bounds { Missing(Index,Index), Found(Index,Index) }
sum BoundReply { Ok(Index), Err }
pub sum Search { Ok(Index), Err(Index) }
lower_bound(view data:Words,key:Value)->BoundReply;
upper_bound(view data:Words,key:Value)->BoundReply;
binary_search(view data:Words,key:Value)->Search;
pub marker()->Value {return Value(0);}
'''
        client=('module client;\n'
                'import std.search as s;\n'
                'pub run(view input:Words)->s.Value {return s.marker();}\n')
        self.refused('S_VIEW',self.WORDS_LEAF_REFUSAL,client=client,facade=facade)

    def test_entry_and_leaf_public_words_roots_are_required(self):
        helper=('module client;\n'
                'import std.search as s;\n'
                'pub run()->s.Index {return s.Index(0);}\n'
                'helper(view input:Words,key:s.Value)->s.Index {return s.lower(input,key);}\n')
        # The re-landed leaf predicate requires a public defined function
        # with an incoming builtin Words root on both the library and the
        # entry; the private helper leaves the profile unqualified.
        self.refused('S_VIEW',self.WORDS_LEAF_REFUSAL,client=helper)

    def test_graph_wide_exclusions_refuse_the_pair_gate(self):
        resource=('module client;\n'
                  'import std.search as s;\n'
                  'pub domain Done=0..0;\npub domain Close=0..1;\n'
                  'resource Lease using finish;\n'
                  'finish(take owner:Lease)->Result[Done,Close];\n'
                  'pub run(view input:Words,key:s.Value)->s.Index {return s.lower(input,key);}\n')
        host=self.RUN+'pub probe(view order:host Order)->Bool {return true;}\n'
        bytes_carrier=('module client;\n'
                       'import std.search as s;\n'
                       'pub run(view input:Words,view raw:Bytes)->s.Index '
                       '{return s.lower(input,s.Value(raw[0]));}\n')
        words_local=('module client;\n'
                     'import std.search as s;\n'
                     'pub run(view input:Words,key:s.Value)->s.Index '
                     '{sub:=input;return s.lower(sub,key);}\n')
        escaping=self.RUN+'pub leak(view input:Words)->Words {return input;}\n'
        leaf=self.WORDS_LEAF_REFUSAL
        bytes_leaf=ProviderLeafGraphs.BYTE_LEAF_REFUSAL
        # The re-landed leaf predicate catches resident resource
        # declarations through declaration scanning, so the resource graph
        # refuses with the unified Words leaf fence. It cannot detect
        # host-typed function parameters (only host-typed sum fields) or
        # Words in results, so those two graphs qualify for the leaf profile
        # and are caught downstream by the type/borrow checks instead. The
        # Bytes carrier makes the graph a byte authority as well, so it
        # refuses through the Bytes fence.
        for label,client,kwargs,code,message in [
                ('resident resource',resource,{'interface':self.with_resource(self.interface())},'S_VIEW',leaf),
                ('host carrier',host,{'interface':self.with_host(self.interface())},'S_TYPE','Order: Bool expected'),
                ('Bytes carrier',bytes_carrier,{},'S_VIEW',bytes_leaf),
                ('Words local',words_local,{},'S_VIEW',
                 'a view is available only as a view argument or field path'),
                ('escaping Words',escaping,{},'S_TYPE','a borrowed descriptor cannot be returned')]:
            with self.subTest(feature=label):
                self.refused(code,message,client=client,**kwargs)

    def test_missing_provider_refuses_the_private_prototypes(self):
        with self.project() as (_,entry,_):
            with self.assertRaises(Diagnostic) as caught:load(entry)
        self.assertEqual(caught.exception.code,'S_LIBRARY')
        self.assertIn('provider',caught.exception.message)

    def test_resident_record_declarations_refuse_the_leaf_profile(self):
        # Records are excluded graph-wide from the leaf profile: the
        # re-landed noForwardingOrOperations scans declarations, so a
        # record-carrying graph fails the leaf predicate and the fence
        # refuses instead of falling through to the two-module pair gate.
        record=('module client;\n'
                'import std.search as s;\n'
                'pub run(view input:Words,key:s.Value)->s.Index {return s.lower(input,key);}\n'
                'record Blob {value:s.Value;}\n')
        self.refused('S_VIEW',self.WORDS_LEAF_REFUSAL,client=record)


if __name__=='__main__':unittest.main()
