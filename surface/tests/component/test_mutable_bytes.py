"""Independent whole mutable-byte contracts; runtime and provider checking separate."""
from contextlib import contextmanager
from copy import deepcopy
import json,re,subprocess,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
from surface.tools.native_frontend import BINARY
from surface.tests.native import Diagnostic, Provider, export, load
from surface.tools import context
from surface.tests.component.test_helper_windows import interface as readonly_interface
ROOT=Path(__file__).resolve().parents[3];HERE=ROOT/'surface/tests/libraries/mutable-bytes'

def interface():
 def procedure(name,args):
  return {'name':name,'params':[],'keyParams':[],'orderParams':[],'formals':[
   {'name':'input','ty':{'kind':'mutbytes'},'entry':True,'ok':True,'err':True},
   *[{'name':n,'ty':{'kind':'word'},'entry':True,'ok':True,'err':True} for n in args],
   {'name':'result','ty':{'kind':'word'},'entry':False,'ok':True,'err':True}]}
 return {'nominals':[],'procedures':[procedure('byte_length',[]),procedure('load_byte',['index']),procedure('store_byte',['index','value']),procedure('write_then_refuse',['index','value'])]}

class MutableBytes(unittest.TestCase):
 @classmethod
 def setUpClass(cls):cls.cases=json.loads((HERE/'CASES.json').read_text())
 def setUp(self):
  original=subprocess.Popen
  def guarded(argv,*args,**kwargs):
   if argv not in (['git','hash-object','--no-filters','--stdin'], [str(BINARY), 'serve']):raise AssertionError('Source-only non-Git process')
   return original(argv,*args,**kwargs)
  guard=patch.object(subprocess,'Popen',side_effect=guarded);guard.start();self.addCleanup(guard.stop)
  guard=patch('surface.tools.core_interface.read_projection',side_effect=AssertionError('Source-only provider query'));guard.start();self.addCleanup(guard.stop)
 @contextmanager
 def checked(self,files=None,*,metadata=None,profile=None):
  files=files or {'source.vive':(HERE/'candidate.vive').read_text()}
  with tempfile.TemporaryDirectory() as directory:
   root=Path(directory)
   for name,text in files.items():p=root/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text)
   library=Provider.for_source(HERE/'provider.vive',deepcopy(interface() if metadata is None else metadata),root)
   options={} if profile is None else {'source_profile':profile}
   yield load(root/'source.vive',library,**options)
 def emit(self,value,entry,style):return export(value, entry, calls=style)
 def test_independent_original_and_additive_effect_histories_stay_distinct(self):
  # These original words preserve the initial, disqualified transport forecast.
  original=self.cases['original_rows'];fill=self.cases['additive_fill_rows'];self.assertEqual(len(original),16);self.assertEqual(len(fill),3);self.assertEqual(len(self.cases['native_only']),4)
  rows={r['id']:r for r in original+fill};self.assertEqual(len(rows),19)
  self.assertEqual(rows['M08-nested-write-order']['expected_words'],[1,507]);self.assertEqual(rows['M08-nested-write-order']['final_hex'],'07cc')
  self.assertEqual(rows['M10-second-write-refuses']['final_hex'],'05cc');self.assertEqual(rows['M12-write-then-Err0']['expected_words'],[0,0])
  for identity in ['M14-write-before-later-Source-trap','M16-write-before-invalid-read-payload']:
   self.assertEqual(rows[identity]['expected_words'],[]);self.assertEqual(rows[identity]['final_hex'],'0009')
  self.assertEqual(rows['F01-zero-count-skips-store']['inputs'],[0,256]);self.assertEqual(rows['F03-OOB-fill-retains-prefix']['final_hex'],'0909')
 def test_informed_Result_transport_uses_existing_Ok_then_Err_contract(self):
  transport=json.loads((HERE/'TRANSPORT.json').read_text());self.assertEqual(transport['tags'],{'Ok':0,'Err':1})
  with self.checked() as checked:
   self.assertEqual(checked.functions['load']['result'], {'Result': ['Byte', 'Code']})
  mapped={}
  for row in self.cases['original_rows']+self.cases['additive_fill_rows']:
   mapped[row['id']]=[] if row['expected']['status']=='trap' else [transport['tags'][row['expected']['reply']],row['expected']['value']]
  self.assertEqual(mapped['M01-empty-length'],[0,0]);self.assertEqual(mapped['M12-write-then-Err0'],[1,0]);self.assertEqual(mapped['M11-write-then-Err19'],[1,19]);self.assertEqual(mapped['F03-OOB-fill-retains-prefix'],[1,7])
  self.assertEqual(transport['native_empty_words'],[0,0])
 def test_normal_public_APIs_are_exact_and_have_edit_access(self):
  with self.checked() as value:
   self.assertFalse(value.observation['resources'])
   for entry,expected in self.cases['api_literals'].items():
    with self.subTest(entry=entry):self.assertEqual(value.api(entry),expected)
 def test_both_emitters_keep_one_mutable_descriptor_without_scalar_copy(self):
  with self.checked() as value:
   for entry in self.cases['entries']:
    for style in ['inline','shared']:
     with self.subTest(entry=entry,style=style):
      core,mapping=self.emit(value,entry,style);self.assertTrue(mapping);self.assertIn(':mutbytes',core)
      self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
      for procedure in re.split(r'(?m)^(?:private )?proc ',core)[1:]:
       header,*body=procedure.splitlines();roots=re.findall(r'\b(\w+):mutbytes\b',header)
       self.assertLessEqual(len(roots),1)
       for line in body:
        tokens=line.split()
        if tokens and tokens[0] in ['set','move','drop','clear']:self.assertTrue(set(tokens[1:]).isdisjoint(roots),line)
 def test_readonly_mixed_escape_and_whole_graph_source_refusals(self):
  adoption=json.loads((HERE/'windows/ADOPTION.json').read_text())
  adopted={row['id']:row for row in adoption['cases']}
  reborrows=json.loads((HERE.parent/'byte-reborrows/ADOPTION.json').read_text())
  adopted.update({row['id']:row for row in reborrows['cases'] if row.get('historical_cases','surface/tests/libraries/mutable-bytes/CASES.json')=='surface/tests/libraries/mutable-bytes/CASES.json'})
  records=json.loads((ROOT/'surface/tests/records/byte-roots/ADOPTION.json').read_text())
  adopted.update({row['id']:row for row in records['cases']})
  self.assertEqual(set(adopted),{'S03-mutable-window','S14-unused-readonly-root','S13-record-mixture','S09-import-graph'})
  for row in self.cases['source_refusals']:
   with self.subTest(case=row['id']):
    if row['id'] in {'S04-two-mutable-roots','S05-mixed-roots','S11-unused-Words'}:
     with self.checked(row['files']):pass
    elif row['id'] in adopted:
     # The original whole-root-only packet is immutable. The separately
     # frozen contracts intentionally supersede these exact admissions.
     self.assertEqual(row['files']['source.vive'],adopted[row['id']]['source'])
     self.assertEqual(row['proposed_code'],adopted[row['id']]['historical_code'])
     if 'files' in adopted[row['id']]:self.assertEqual(row['files'],adopted[row['id']]['files'])
     with self.checked(row['files']):pass
    else:
     with self.assertRaises(Diagnostic) as caught:
      with self.checked(row['files']):pass
     codes={'S07-return-descriptor':'S_TYPE','S10-unused-host':'S_TYPE','S12-closed-resource-mixture':'S_LIBRARY'}
     self.assertEqual(caught.exception.code,codes.get(row['id'],row['proposed_code']))
 def test_mutable_provider_requires_exact_carrier_retention_and_closed_formals(self):
  for row in self.cases['provider_refusals']:
   data=interface();proc=data['procedures'][0];root=proc['formals'][0];identity=row['id']
   if identity=='P01-readonly-carrier':root['ty']={'kind':'bytes'}
   elif identity=='P02-not-retained-ok':root['ok']=False
   elif identity=='P03-not-retained-err':root['err']=False
   elif identity=='P04-vacant-entry':root['entry']=False
   elif identity=='P05-word-carrier':root['ty']={'kind':'word'}
   else:proc['params']=['T']
   with self.subTest(case=identity):
    with self.assertRaises(Diagnostic) as caught:
     with self.checked(metadata=data):pass
    self.assertEqual(caught.exception.code,row['proposed_code'])
 def test_raw_profile_grants_no_mutable_capability(self):
  with self.assertRaises(Diagnostic) as caught:
   with self.checked(profile='control'):pass
  self.assertEqual(self.cases['raw_profile']['proposed_code'],'S_UNSUPPORTED')
  self.assertEqual(caught.exception.code,'S_VIEW')
 def test_ordinary_Bytes_domain_and_old_readonly_API_remain_unchanged(self):
  row=self.cases['scalar_Bytes_control']
  with self.checked({'source.vive':row['source']}) as value:
   self.assertEqual(value.api()['profile'],'scalar-0')
   for style in ['inline','shared']:self.assertNotIn(':mutbytes',self.emit(value,'identity',style)[0])
  old=ROOT/'surface/tests/algorithms/crc32';source=(old/'candidate.vive').read_text();library=Provider.for_source(ROOT/'surface/tests/libraries/borrowed-bytes/helpers/provider.vive',readonly_interface())
  with tempfile.TemporaryDirectory() as directory:
   path=Path(directory)/'source.vive';path.write_text(source);value=load(path,library)
   self.assertEqual(value.api('whole'),json.loads((old/'CASES.json').read_text())['api_literals']['whole'])
   core,_=self.emit(value,'whole','inline');self.assertIn(':bytes',core);self.assertNotIn(':mutbytes',core)
 def test_context_serializes_edit_root_and_complete_result_domain_facts(self):
  with self.checked() as value:
   view=context.describe(value,'ordered',dependencies=True);root=view['functions']['ordered']
   self.assertEqual(root['parameters'],[['input','Bytes','edit'],['a','Value'],['b','Value']]);self.assertEqual(root['result'],'Result[Word,Code]')
   self.assertIn('store_byte',view['functions']);self.assertEqual(view['domains']['Byte'],[0,255]);self.assertEqual(view['domains']['Code'],[0,31]);json.dumps(view)

if __name__=='__main__':unittest.main()
