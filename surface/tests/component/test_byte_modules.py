"""Independent two-module readonly Bytes contracts, no Core/native execution."""
from contextlib import contextmanager
from dataclasses import replace
from copy import deepcopy
import hashlib,json
from pathlib import Path
import subprocess,tempfile,unittest
from unittest.mock import patch
from surface.compiler.frontend import Checked,Diagnostic,Emitter,Token
from surface.compiler import count_iteration as counts
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.modules import Graph,load
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
from surface.tests.component.test_helper_windows import interface

ROOT=Path(__file__).resolve().parents[3];HERE=ROOT/'surface/tests/libraries/borrowed-bytes/modules'

def files_for(cases,row=None):
 files={name:(HERE/path).read_text() for name,path in cases['accepted'][0]['files'].items()}
 if row:
  source=files[row['file']]
  for before,after in row.get('replace_once',[]):
   if source.count(before)!=1:raise ValueError('literal edit not unique: '+before)
   source=source.replace(before,after,1)
  files[row['file']]=source+row.get('append','');files.update(row.get('extra_files',{}))
 return files

class ByteModules(unittest.TestCase):
 @classmethod
 def setUpClass(cls):cls.cases=json.loads((HERE/'CASES.json').read_text())
 def setUp(self):
  original=subprocess.Popen
  def guarded(argv,*args,**kw):
   if argv!=['git','hash-object','--no-filters','--stdin']:raise AssertionError('Source-only test launched non-Git process')
   return original(argv,*args,**kw)
  guard=patch.object(subprocess,'Popen',side_effect=guarded);guard.start();self.addCleanup(guard.stop)
  guard=patch('surface.compiler.core_interface.read_projection',side_effect=AssertionError('provider query'));guard.start();self.addCleanup(guard.stop)
 @contextmanager
 def checked(self,files,*,profile=SourceProfile.READONLY_BYTES,provider=True,capture=False):
  with tempfile.TemporaryDirectory() as directory:
   root=Path(directory)
   for name,text in files.items():p=root/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text)
   library=CoreLibrary.for_source(HERE/'packet/provider.vive',deepcopy(interface()),root) if provider else None
   if capture:
    seen={}
    def receiver(*args,**kwargs):
     seen['parsed']=deepcopy(kwargs['parsed']);seen['library']=args[1] if len(args)>1 else kwargs.get('library');return Checked(*args,**kwargs)
    with patch('surface.compiler.modules.Checked',side_effect=receiver):value=load(root/'source.vive',library,source_profile=profile)
    yield value,seen['parsed'],seen['library']
   else:yield load(root/'source.vive',library,source_profile=profile)
 def emit(self,value,entry,style):return Emitter(value).program_export(entry) if style=='inline' else emit_shared(value,entry)
 def test_exact_algorithm_provider_reuse_and_runtime_history_labels(self):
  original=ROOT/'surface/tests/algorithms/crc32'
  for path,blob in [('packet/crc32_bytes.vive','19498ad2ad58d0e99f19345a76d525c9df632f59'),('packet/provider.vive','6c90679f8d87cb08f9527a1038377a426b6949fb')]:
   data=(HERE/path).read_bytes();self.assertEqual(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),blob)
  reused=json.loads((original/'CASES.json').read_text())
  self.assertEqual(len(reused['lawful_window_cases']),16);self.assertEqual(len(reused['scripted_provider_refusals']),2)
  self.assertIn('explicit reuse',self.cases['exact_reuse']['runtime']['classification'])
 def test_public_wrapper_apis_canonical_nominal_domains_and_private_prototypes(self):
  with self.checked(files_for(self.cases)) as value:
   for entry,expected in self.cases['api_literals'].items():self.assertEqual(value.api(entry),expected)
   self.assertNotIn('crc32_bytes.Byte',value.api()['domains'])
   self.assertNotIn('crc32_bytes.checksum',value.api()['functions'])
   self.assertEqual(set(value.module_sources),{'source.vive','crc32_bytes.vive'})
 def test_both_routes_preserve_executable_source_maps_and_provider_calls(self):
  with self.checked(files_for(self.cases)) as value:
   for entry in ['whole','window']:
    for style in ['inline','shared']:
     with self.subTest(entry=entry,style=style):
      core,mapping=self.emit(value,entry,style);self.assertTrue(mapping)
      self.assertIn('call read_size ',core);self.assertIn('call read_first ',core)
      self.assertNotIn('crc32_ieee_update',core)
      self.assertEqual({row['source'] for row in mapping},{'source.vive','crc32_bytes.vive'})
      self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
 def test_frozen_nominal_visibility_and_whole_graph_refusals(self):
  for row in self.cases['refused']:
   with self.subTest(case=row['id']):
    with self.assertRaises(Diagnostic) as caught:
     with self.checked(files_for(self.cases,row)):pass
    reviewed={'N01-same-shaped-local-Count':'S_VISIBILITY','N05-unused-resource':'S_OPERATION',
              'N09-unused-operation':'S_BODY_SCOPE','N12-shadowed-Bytes-is-scalar':'S_IMPORT'}
    self.assertEqual(caught.exception.code,reviewed.get(row['id'],row['proposed_code']))
 def test_informed_isolated_nominal_closed_resource_and_lexical_Bytes_controls(self):
  packet=json.loads((HERE/'informed/CASES.json').read_text())
  rows=[*packet['cases'],json.loads((HERE/'informed/public-shadow.json').read_text())]
  for row in rows:
   with self.subTest(case=row['id']):
    with self.assertRaises(Diagnostic) as caught:
     with self.checked(files_for(self.cases,row)):pass
    reviewed={'I03-shadow-Bytes-after-import':'S_VISIBILITY','I04-public-shadow-Bytes-after-import':'S_RESOURCE'}
    expected=reviewed.get(row['id'],row['proposed_code'])
    self.assertEqual(caught.exception.code,expected)
 def test_raw_profile_and_missing_provider_cannot_acquire_authority(self):
  for row in self.cases['profile_refusals']:
   kw={'profile':SourceProfile.CONTROL} if row.get('profile')=='CONTROL' else {'provider':False}
   with self.subTest(case=row['id']):
    with self.assertRaises(Diagnostic) as caught:
     with self.checked(files_for(self.cases),**kw):pass
    # Exact frozen CONTROL program has an earlier existing window-parser fence.
    expected='S_SYNTAX' if row['id']=='N13-raw-control-profile' else row['proposed_code']
    if row['id']=='N13-raw-control-profile':self.assertEqual(row['proposed_code'],'S_UNSUPPORTED')
    self.assertEqual(caught.exception.code,expected)
 def test_informed_no_window_raw_count_view_reaches_existing_profile_fence(self):
  source=(HERE/'informed/raw-no-window.vive').read_text()
  with self.assertRaises(Diagnostic) as caught:Checked(source,source_profile=SourceProfile.CONTROL)
  self.assertEqual(caught.exception.code,'S_UNSUPPORTED')
 def test_scalar_named_Bytes_import_preserves_lexical_value_identity(self):
  row=self.cases['legacy_scalar_shadow']
  for profile in [SourceProfile.CONTROL,SourceProfile.READONLY_BYTES]:
   with self.checked(row['files'],profile=profile) as value:
    self.assertEqual(value.api('identity')['profile'],'scalar-0');self.assertEqual(value.api()['domains'],row['domains'])
    for style in ['inline','shared']:self.assertNotIn(':bytes',self.emit(value,'identity',style)[0])
 def test_original_parsed_graph_complete_facts_and_missing_metadata(self):
  with tempfile.TemporaryDirectory() as directory:
   root=Path(directory)
   for name,text in files_for(self.cases).items():(root/name).write_text(text)
   graph=Graph(root/'source.vive',source_profile=SourceProfile.READONLY_BYTES)
   graph.read(graph.entry,Token('',1,1,graph.entry.name))
   groups=tuple(counts.parsed_group(m.functions,m.domains,m.parser,module=m.name,
    aliases=tuple((a,child.name) for a,child in m.imports.items())) for m in graph.modules.values())
   self.assertIs(counts.preflight(groups,SourceProfile.READONLY_BYTES),False)
   for field in ['public','imports','projections']:
    wrong=(replace(groups[0],**{field:None}),*groups[1:])
    with self.subTest(field=field),self.assertRaises(Diagnostic) as caught:counts.preflight(wrong,SourceProfile.READONLY_BYTES)
    self.assertEqual(caught.exception.code,self.cases['authority']['original_missing_field_code'])
 def test_complete_Linked_partition_rechecks_current_graph(self):
  with self.checked(files_for(self.cases),capture=True) as (value,parsed,library):
   replay=Checked(files_for(self.cases)['source.vive'],library,parsed=deepcopy(parsed),source_profile=SourceProfile.READONLY_BYTES)
   self.assertEqual(replay.api('window'),value.api('window'))
 def test_missing_stale_overlapping_Linked_partitions_and_aliases_refuse(self):
  for defect in self.cases['authority']['variants']:
   with self.subTest(defect=defect),self.checked(files_for(self.cases),capture=True) as (value,parsed,library):
    parts=parsed.count_authority
    if defect=='empty':parsed.count_authority=()
    elif defect=='missing-module':parsed.count_authority=parts[:1]
    elif defect=='omitted-function':
     parsed.count_authority=tuple(replace(part,functions=part.functions-{'crc32_bytes.checksum'}) for part in parts)
    elif defect=='overlap':parsed.count_authority=(*parts,parts[-1])
    else:
     first,*rest=parts;parsed.count_authority=(replace(first,aliases=(('crc','absent'),)),*rest)
    with self.assertRaises(Diagnostic) as caught:Checked(files_for(self.cases)['source.vive'],library,parsed=parsed,source_profile=SourceProfile.READONLY_BYTES)
    self.assertEqual(caught.exception.code,self.cases['authority']['linked_incomplete_code'])

if __name__=='__main__':unittest.main()
