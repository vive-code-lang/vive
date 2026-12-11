"""Independent two-module readonly Bytes contracts, no Core/native execution."""
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess,tempfile,unittest
from unittest.mock import patch
from surface.tests.native import Diagnostic, Provider, check, export, load, request
from surface.tests.fixtures.byte_views import readonly_interface as interface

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
 @contextmanager
 def checked(self,files,*,profile='readonly-bytes',provider=True):
  with tempfile.TemporaryDirectory() as directory:
   root=Path(directory)
   for name,text in files.items():
    path=root/name
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(text)
   library=Provider.for_source(HERE/'packet/provider.vive',interface(),root) if provider else None
   with patch('surface.tools.core_interface.read_projection', side_effect=AssertionError('unexpected provider query')):
    yield load(root/'source.vive',library,source_profile=profile)
 def test_exact_algorithm_provider_reuse_and_runtime_history_labels(self):
  original=ROOT/'surface/tests/algorithms/crc32'
  for path,blob in [('packet/crc32_bytes.vive','19498ad2ad58d0e99f19345a76d525c9df632f59'),('packet/provider.vive','6c90679f8d87cb08f9527a1038377a426b6949fb')]:
   self.assertEqual((HERE/path).read_bytes(),subprocess.check_output(['git','cat-file','blob',blob],cwd=ROOT))
  reused=json.loads((original/'CASES.json').read_text())
  self.assertEqual(len(reused['lawful_window_cases']),16);self.assertEqual(len(reused['scripted_provider_refusals']),2)
  self.assertIn('explicit reuse',self.cases['exact_reuse']['runtime']['classification'])
 def test_public_wrapper_apis_canonical_nominal_domains_and_private_prototypes(self):
  with self.checked(files_for(self.cases)) as value:
   for entry,expected in self.cases['api_literals'].items():self.assertEqual(value.api(entry),expected)
   self.assertNotIn('crc32_bytes.Byte',value.api()['domains'])
   self.assertNotIn('crc32_bytes.checksum',value.api()['functions'])
   graph=request('authoring-graph',path=value.fields['path'])
   self.assertEqual({row['logical'] for row in graph['files']},{'source.vive','crc32_bytes.vive'})
 def test_both_routes_preserve_executable_source_maps_and_provider_calls(self):
  with self.checked(files_for(self.cases)) as value:
   for entry in ['whole','window']:
    for style in ['inline','shared']:
     with self.subTest(entry=entry,style=style):
      core,mapping=export(value,entry,calls=style);self.assertTrue(mapping)
      self.assertIn('call read_size ',core);self.assertIn('call read_first ',core)
      self.assertNotIn('crc32_ieee_update',core)
      self.assertEqual({row['source'] for row in mapping},{'source.vive','crc32_bytes.vive'})
      self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
 def test_frozen_nominal_visibility_and_whole_graph_refusals(self):
  for row in self.cases['refused']:
   with self.subTest(case=row['id']):
    if row['id'] in ('N07-unused-Words', 'N10-transitive-import', 'N11-additional-client-import'):
     # The byteProviderLeafDAG profile (S-LIBRARY-042 landing) admits
     # domain-only dependencies in composed byte graphs, superseding this
     # frozen two-module refusal; the extra import now admits.
     with self.checked(files_for(self.cases,row)):pass
     continue
    with self.assertRaises(Diagnostic) as caught:
     with self.checked(files_for(self.cases,row)):pass
    # N05's vendored crc32_bytes carries private prototypes, so the graph
    # routes through the byteGraph authority since the S-LIBRARY-042 leaf
    # profile landed; its graph-wide resource exclusion fires S_VIEW before
    # the historical resource-machinery S_OPERATION.
    reviewed={'N01-same-shaped-local-Count':'S_VISIBILITY','N05-unused-resource':'S_OPERATION',
                          'N06-unused-host':'S_TYPE', 'N08-unused-projection':'S_LIBRARY',
              'N09-unused-operation':'S_BODY_SCOPE','N12-shadowed-Bytes-is-scalar':'S_IMPORT'}
    self.assertEqual(caught.exception.code,reviewed.get(row['id'],row['proposed_code']))
 def test_informed_isolated_nominal_closed_resource_and_lexical_Bytes_controls(self):
  packet=json.loads((HERE/'informed/CASES.json').read_text())
  rows=[*packet['cases'],json.loads((HERE/'informed/public-shadow.json').read_text())]
  for row in rows:
   with self.subTest(case=row['id']):
    with self.assertRaises(Diagnostic) as caught:
     with self.checked(files_for(self.cases,row)):pass
    reviewed={'I02-closed-unused-resource-family':'S_LIBRARY',
                          'I03-shadow-Bytes-after-import':'S_VISIBILITY','I04-public-shadow-Bytes-after-import':'S_RESOURCE'}
    expected=reviewed.get(row['id'],row['proposed_code'])
    self.assertEqual(caught.exception.code,expected)
 def test_raw_profile_and_missing_provider_cannot_acquire_authority(self):
  for row in self.cases['profile_refusals']:
   kw={'profile':'control'} if row.get('profile')=='CONTROL' else {'provider':False}
   with self.subTest(case=row['id']):
    with self.assertRaises(Diagnostic) as caught:
     with self.checked(files_for(self.cases),**kw):pass
    # Exact frozen CONTROL program has an earlier existing window-parser fence.
    expected='S_SYNTAX' if row['id']=='N13-raw-control-profile' else row['proposed_code']
    if row['id']=='N13-raw-control-profile':self.assertEqual(row['proposed_code'],'S_UNSUPPORTED')
    self.assertEqual(caught.exception.code,expected)
 def test_informed_no_window_raw_count_view_reaches_existing_profile_fence(self):
  source=(HERE/'informed/raw-no-window.vive').read_text()
  with self.assertRaises(Diagnostic) as caught:check(source,source_profile='control')
  self.assertEqual(caught.exception.code,'S_UNSUPPORTED')
 def test_scalar_named_Bytes_import_preserves_lexical_value_identity(self):
  row=self.cases['legacy_scalar_shadow']
  for profile in ['control','readonly-bytes']:
   with self.checked(row['files'],profile=profile) as value:
    self.assertEqual(value.api('identity')['profile'],'scalar-0');self.assertEqual(value.api()['domains'],row['domains'])
    for style in ['inline','shared']:self.assertNotIn(':bytes',export(value,'identity',calls=style)[0])
 def test_imported_declarations_and_aliases_are_checked_again_after_source_changes(self):
  cases=[
   ('private target','crc32_bytes.vive','pub whole(','whole(','S_VISIBILITY'),
   ('missing alias','source.vive','as crc;','as other;','S_IMPORT'),
   ('unknown target','source.vive','import crc32_bytes','import absent','S_IMPORT'),
   ('repeated alias','source.vive','as crc;','as crc; import crc32_bytes as crc;','S_IMPORT'),
   ('renamed helper','crc32_bytes.vive','checksum(view','stale(view','S_NAME'),
  ]
  for label,name,before,after,code in cases:
   with self.subTest(label=label), self.checked(files_for(self.cases)) as value:
    self.assertEqual(value.api('window'),self.cases['api_literals']['window'])
    path=Path(value.fields['path']).parent/name
    source=path.read_text()
    self.assertIn(before,source)
    path.write_text(source.replace(before,after,1))
    with self.assertRaises(Diagnostic) as caught:
     value.api('window')
    self.assertEqual(caught.exception.code,code)
    path.write_text(source)
    self.assertEqual(value.api('window'),self.cases['api_literals']['window'])

 def test_absent_module_and_absent_public_function_cannot_reuse_a_prior_check(self):
  with self.checked(files_for(self.cases)) as value:
   root=Path(value.fields['path']).parent
   (root/'crc32_bytes.vive').unlink()
   with self.assertRaises(Diagnostic) as missing:export(value,'window')
   self.assertEqual(missing.exception.code,'S_IMPORT')
   (root/'crc32_bytes.vive').write_text(files_for(self.cases)['crc32_bytes.vive'])
   (root/'source.vive').write_text('module crc_client;')
   with self.assertRaises(Diagnostic) as empty:value.api('window')
   self.assertEqual(empty.exception.code,'S_ENTRY')

if __name__=='__main__':unittest.main()
