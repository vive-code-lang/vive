"""Frozen static byte forwarding contracts; Core/runtime qualification separate."""
from contextlib import contextmanager
import json,subprocess,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
from surface.tests.native import Diagnostic, Provider, export, load
from surface.tools.core_interface import ProviderSource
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
 def test_exact_algorithm_provider_copies_and_distinct_prefix_oracle(self):
  for path,blob in [('packet/crc32_bytes.vive',self.cases['reuse']['library_blob']),('packet/provider.vive',self.cases['reuse']['provider_blob'])]:
   self.assertEqual((HERE/path).read_bytes(),subprocess.check_output(['git','cat-file','blob',blob],cwd=ROOT))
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
      core,mapping=export(value,entry,calls=style);self.assertTrue(mapping)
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
   options={'profile':'control'} if row.get('profile')=='CONTROL' else {'provider':False}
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
  with self.checked(files_for(self.cases)) as value:
   root=Path(value.fields['path']).parent
   initial={name:(root/name).read_bytes() for name in files_for(self.cases)}
   revision=context.inspect(root/'source.vive','prefix',library=ProviderSource(Path(value.fields['provider']),value.fields['providerInterface']))['revision']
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
 def test_forwarding_rechecks_visibility_imports_and_bound_formals(self):
  edits=[
   ('private target','crc32_bytes.vive','pub window(','window(','S_VISIBILITY'),
   ('removed target','crc32_bytes.vive','pub window(','pub renamed(','S_VISIBILITY'),
   ('missing module','source.vive','import crc32_bytes','import absent','S_IMPORT'),
   ('duplicate qualifier','source.vive','as crc;','as crc; import crc32_bytes as crc;','S_IMPORT'),
   ('wrong qualifier','source.vive','pub prefix = crc.window','pub prefix = other.window','S_IMPORT'),
   ('missing bound formal','source.vive','(first:0)','(missing:0)','S_FORWARD'),
  ]
  for label,name,before,after,code in edits:
   with self.subTest(label=label),self.checked(files_for(self.cases)) as value:
    path=Path(value.fields['path']).parent/name
    text=path.read_text()
    self.assertIn(before,text)
    path.write_text(text.replace(before,after,1))
    with self.assertRaises(Diagnostic) as caught:export(value,'prefix')
    self.assertEqual(caught.exception.code,code)
    path.write_text(text)
    self.assertEqual(value.api('prefix'),self.cases['api_literals']['prefix'])

 def test_deleting_the_forwarder_revokes_its_public_entry(self):
  with self.checked(files_for(self.cases)) as value:
   path=Path(value.fields['path'])
   text=path.read_text()
   path.write_text(text.replace('pub prefix = crc.window(first:0);',''))
   with self.assertRaises(Diagnostic) as caught:value.api('prefix')
   self.assertEqual(caught.exception.code,'S_ENTRY')
   self.assertEqual(value.api('window'),self.cases['api_literals']['window'])

if __name__=='__main__':unittest.main()
