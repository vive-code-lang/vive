"""Frozen static byte forwarding contracts; Core/runtime qualification separate."""
from contextlib import contextmanager
from copy import deepcopy
from dataclasses import replace
import hashlib,json,subprocess,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
from surface.compiler.frontend import Checked,Diagnostic,Emitter
from surface.compiler import count_iteration as counts
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.modules import load
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
from surface.tests.component.test_helper_windows import interface
from surface.tools import context,edit
ROOT=Path(__file__).resolve().parents[3];HERE=ROOT/'surface/tests/libraries/borrowed-bytes/forwarding'

def files_for(cases,row=None,explicit=False):
 files={name:(HERE/path).read_text() for name,path in cases['files'].items()}
 if explicit:files['source.vive']=(HERE/cases['explicit_client']).read_text()
 if row:
  text=files[row['file']]
  for before,after in row.get('replace_once',[]):
   if text.count(before)!=1:raise ValueError('literal replacement not unique')
   text=text.replace(before,after,1)
  files[row['file']]=text+row.get('append','');files.update(row.get('extra_files',{}))
 return files

class ByteForwarding(unittest.TestCase):
 @classmethod
 def setUpClass(cls):cls.cases=json.loads((HERE/'CASES.json').read_text())
 def setUp(self):
  original=subprocess.Popen
  def guarded(argv,*args,**kwargs):
   if argv!=['git','hash-object','--no-filters','--stdin']:raise AssertionError('Source-only non-Git process')
   return original(argv,*args,**kwargs)
  guard=patch.object(subprocess,'Popen',side_effect=guarded);guard.start();self.addCleanup(guard.stop)
  guard=patch('surface.compiler.core_interface.read_projection',side_effect=AssertionError('provider query'));guard.start();self.addCleanup(guard.stop)
 @contextmanager
 def checked(self,files,*,profile=SourceProfile.READONLY_BYTES,provider=True,capture=False):
  with tempfile.TemporaryDirectory() as directory:
   root=Path(directory)
   for name,text in files.items():p=root/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text)
   library=CoreLibrary.for_source(HERE/'packet/provider.vive',deepcopy(interface()),root) if provider else None
   if capture:
    seen={'provider':library}
    def receiver(*args,**kwargs):
     seen['parsed']=deepcopy(kwargs['parsed']);seen['library']=args[1] if len(args)>1 else kwargs.get('library');return Checked(*args,**kwargs)
    original_preflight=counts.preflight
    def original_probe(groups,profile):
     groups=tuple(groups)
     if 'original_groups' not in seen:seen['original_groups']=deepcopy(groups)
     return original_preflight(groups,profile)
    with patch('surface.compiler.modules.Checked',side_effect=receiver),patch('surface.compiler.count_iteration.preflight',side_effect=original_probe):value=load(root/'source.vive',library,source_profile=profile)
    yield value,root,seen
   else:yield load(root/'source.vive',library,source_profile=profile)
 def emit(self,checked,entry,style):return Emitter(checked).program_export(entry) if style=='inline' else emit_shared(checked,entry)
 def test_exact_algorithm_provider_copies_and_distinct_prefix_oracle(self):
  for path,blob in [('packet/crc32_bytes.vive',self.cases['reuse']['library_blob']),('packet/provider.vive',self.cases['reuse']['provider_blob'])]:
   data=(HERE/path).read_bytes();self.assertEqual(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),blob)
  rows=self.cases['prefix_rows'];self.assertEqual(len(rows),6)
  self.assertEqual(rows[1]['expected_words'],[1,3421780262]);self.assertEqual(rows[2]['expected_words'],[1,3545776940])
  self.assertEqual(sum(r['expected']['status']=='trap' for r in rows),2)
  reused=json.loads((ROOT/self.cases['reuse']['runtime_packet']).read_text())
  self.assertEqual(len(reused['lawful_window_cases']),16);self.assertEqual(len(reused['scripted_provider_refusals']),2)
 def test_static_and_explicit_apis_preserve_exact_unbound_parameters_and_only_view(self):
  for explicit in [False,True]:
   with self.subTest(explicit=explicit),self.checked(files_for(self.cases,explicit=explicit)) as value:
    for entry,expected in self.cases['api_literals'].items():self.assertEqual(value.api(entry),expected)
    self.assertEqual(value.api('prefix')['functions']['prefix']['parameters'],[['input','Bytes'],['last','crc32_bytes.Count']])
 def test_both_routes_retain_executable_origins_and_checked_provider_calls(self):
  with self.checked(files_for(self.cases)) as value:
   for entry in ['whole','window','prefix']:
    for style in ['inline','shared']:
     with self.subTest(entry=entry,style=style):
      core,mapping=self.emit(value,entry,style);self.assertTrue(mapping)
      self.assertIn('call read_size ',core);self.assertIn('call read_first ',core)
      self.assertEqual({r['source'] for r in mapping},{'source.vive','crc32_bytes.vive'})
      self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
 def test_frozen_binding_visibility_mode_and_graph_refusals(self):
  for row in self.cases['refused']:
   with self.subTest(case=row['id']):
    if row['id']=='N12-edit-target':
     adoption=json.loads((ROOT/'surface/tests/libraries/mutable-byte-forwarding/ADOPTION.json').read_text())
     adopted=next(item for item in adoption['cases'] if item['id']=='readonly-forwarding-N12-edit-target')
     files=files_for(self.cases,row)
     self.assertEqual(files,adopted['files']);self.assertEqual(row['proposed_code'],adopted['historical_proposed_code'])
     with self.checked(files) as value:self.assertEqual(value.api('whole'),adopted['selected_api'])
    else:
     with self.assertRaises(Diagnostic) as caught:
      with self.checked(files_for(self.cases,row)):pass
     reviewed={'N13-take-target':'S_VIEW'}
     self.assertEqual(caught.exception.code,reviewed.get(row['id'],row['proposed_code']))
 def test_raw_profile_and_missing_provider_remain_refused(self):
  for row in self.cases['profiles']:
   options={'profile':SourceProfile.CONTROL} if row.get('profile')=='CONTROL' else {'provider':False}
   with self.subTest(case=row['id']):
    with self.assertRaises(Diagnostic) as caught:
     with self.checked(files_for(self.cases),**options):pass
    expected='S_UNSUPPORTED' if row['id']=='R02-missing-provider' else row['proposed_code']
    self.assertEqual(caught.exception.code,expected)
 def test_static_context_keeps_authored_declaration_and_bound_literal(self):
  with self.checked(files_for(self.cases)) as value:
   view=context.describe(value,'prefix',dependencies=True);functions=view['functions']
   self.assertEqual(functions['prefix']['declaration'],'pub prefix = crc.window(first:0);')
   self.assertEqual(functions['prefix']['bound_literals'],[['first',0]])
   self.assertEqual(functions['prefix']['parameters'],[['input','Bytes','view'],['last','crc32_bytes.Count']])
   self.assertIn('crc32_bytes.window',functions);self.assertIn('crc32_bytes.checksum',functions)
   self.assertEqual({r['source'] for r in functions.values()},{'source.vive','crc32_bytes.vive'})
 def test_static_declaration_has_no_body_editor_authority_or_file_mutation(self):
  with self.checked(files_for(self.cases),capture=True) as (value,root,seen):
   initial={name:(root/name).read_bytes() for name in files_for(self.cases)}
   revision=context.inspect(root/'source.vive','prefix',library=seen['provider'])['revision']
   for action in [lambda:edit.inspect(root/'source.vive','prefix'),lambda:edit.apply(root/'source.vive','prefix',revision,'{return crc.whole(input);}')]:
    with self.assertRaises(edit.EditError) as caught:action()
    self.assertEqual(caught.exception.code,'E_ENTRY')
   self.assertEqual({name:(root/name).read_bytes() for name in initial},initial)
 def test_no_count_forwarding_remains_outside_this_slice(self):
  # Informed boundary control: a legal explicit byte wrapper need not contain
  # count syntax; the new static profile deliberately still requires it.
  files={'source.vive': 'module client; import crc32_bytes as crc; pub sized = crc.sized();',
   'crc32_bytes.vive': ('module crc32_bytes; pub domain Count=0..4294967295; '
    'pub sum Size {Err,Ok(Count)} read_size(view input:Bytes)->Size; '
    'pub sized(view input:Bytes)->Size {return read_size(input);}')}
  explicit=dict(files,**{'source.vive': 'module client; import crc32_bytes as crc; '
   'pub sized(view input:Bytes)->crc.Size {return crc.sized(input);}'})
  with self.checked(explicit):pass
  with self.assertRaises(Diagnostic) as caught:
   with self.checked(files):pass
  self.assertEqual(caught.exception.code,'S_VIEW')
 def test_original_group_missing_facts_and_Linked_partition_omissions_refuse(self):
  with self.checked(files_for(self.cases),capture=True) as (value,root,seen):
   groups=seen['original_groups'];self.assertIs(counts.preflight(groups,SourceProfile.READONLY_BYTES),False)
   for field in ['public','imports','projections']:
    with self.subTest(field=field),self.assertRaises(Diagnostic) as caught:counts.preflight((replace(groups[0],**{field:None}),*groups[1:]),SourceProfile.READONLY_BYTES)
    self.assertEqual(caught.exception.code,'S_VIEW')
   for defect in ['empty','omitted-prefix','overlap','alias-target']:
    with self.subTest(defect=defect):
     parsed=deepcopy(seen['parsed']);parts=parsed.count_authority
     if defect=='empty':parsed.count_authority=()
     elif defect=='omitted-prefix':parsed.count_authority=tuple(replace(p,functions=p.functions-{'prefix'}) for p in parts)
     elif defect=='overlap':parsed.count_authority=(*parts,parts[-1])
     else:
      first,*rest=parts;parsed.count_authority=(replace(first,aliases=(('crc','absent'),)),*rest)
     with self.assertRaises(Diagnostic) as caught:Checked(files_for(self.cases)['source.vive'],seen['library'],parsed=parsed,source_profile=SourceProfile.READONLY_BYTES)
     self.assertEqual(caught.exception.code,self.cases['authority']['linked_missing_partition_code'])

if __name__=='__main__':unittest.main()
