"""Source-only readonly-loan authority/effects contracts; Core admission separate."""
from contextlib import contextmanager
from copy import deepcopy
import json,re,subprocess,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
from surface.tools.native_frontend import BINARY
from surface.tests.native import Diagnostic, Provider, export, load
from surface.tests.component.test_mutable_bytes import interface as mutable_interface
ROOT=Path(__file__).resolve().parents[3];HERE=ROOT/'surface/tests/libraries/byte-reborrows'

def interface():
 data=mutable_interface()
 for name,err in [('observe',True),('first',False)]:
  data['procedures'].append({'name':name,'params':[],'keyParams':[],'orderParams':[],'formals':[
   {'name':'input','ty':{'kind':'bytes'},'entry':True,'ok':True,'err':True},
   {'name':'value','ty':{'kind':'word'},'entry':False,'ok':True,'err':err}]})
 return data

def procedures(core):
    result = {}
    for block in re.split(r'(?m)^(?:private )?proc ', core)[1:]:
        header, *body = block.splitlines()
        formals = dict(re.findall(r'\b(\w+)\??:(mutbytes|bytes)\b', header))
        locals_ = {name: kind for line in body if line.lstrip().startswith('locals ')
                   for name, kind in re.findall(r'\b(\w+)\??:(mutbytes|bytes)\b', line)}
        result[header.split()[0]] = (formals, {**formals, **locals_}, body)
    return result


def readonly_boundary(test, core, target):
    found = False
    for caller, (formals, slots, body) in procedures(core).items():
        for index, line in enumerate(body):
            words = line.split()
            if len(words) < 3 or words[:2] != ['call', target]:
                continue
            found = True
            root = words[2].split('[', 1)[0]
            test.assertEqual(slots.get(root), 'bytes', line)
            if root in formals:
                continue
            # A local reborrow narrows the descriptor before the Core call.
            window = next(row.split() for row in reversed(body[:index])
                          if row.split()[:2] == ['bytes.window', root])
            test.assertIn(window[2], slots)
            for label in words[words.index('->') + 1:]:
                start = body.index(label + ':', index) + 1
                edge = []
                for row in body[start:]:
                    if row.endswith(':'):
                        break
                    edge.append(row.split())
                test.assertIn(['drop', root], edge)
    test.assertTrue(found, 'missing actual readonly provider call ' + target)


class ByteReborrows(unittest.TestCase):
 @classmethod
 def setUpClass(cls):cls.cases=json.loads((HERE/'CASES.json').read_text())
 def setUp(self):
  original=subprocess.Popen
  def guarded(argv,*args,**kwargs):
   if argv not in (['git','hash-object','--no-filters','--stdin'], [str(BINARY), 'serve']):raise AssertionError('Source-only non-Git process')
   return original(argv,*args,**kwargs)
  guard=patch.object(subprocess,'Popen',side_effect=guarded);guard.start();self.addCleanup(guard.stop)
  guard=patch('surface.tools.core_interface.read_projection',side_effect=AssertionError('Source-only Core query'));guard.start();self.addCleanup(guard.stop)
 @contextmanager
 def checked(self,source=None,*,provider=None,metadata=None):
  source=(HERE/'candidate.vive').read_text() if source is None else source
  with tempfile.TemporaryDirectory() as directory:
   root=Path(directory);path=root/'source.vive';path.write_text(source)
   library=Provider.for_source(provider or HERE/'provider.vive',deepcopy(interface() if metadata is None else metadata),root)
   yield load(path,library)
 def emit(self,value,entry,style):return export(value, entry, calls=style)
 def test_manual_rows_keep_Result_and_named_sum_transports_distinct(self):
  rows=self.cases['original_rows'];self.assertEqual(len(rows),12);self.assertEqual(len({r['id'] for r in rows}),12)
  byid={r['id']:r for r in rows}
  self.assertEqual(byid['R01-whole-write-read-write']['expected_words'],[0,507])
  self.assertEqual(byid['R05-parent-after-read-Err']['expected_words'],[1,11]);self.assertEqual(byid['R05-parent-after-read-Err']['final_bytes'],[9,20,30])
  self.assertEqual(byid['R11-nullary-Err-on-empty-root']['expected_words'],[0,0]);self.assertEqual(byid['R12-nullary-shape-Ok-high-byte']['expected_words'],[1,128])
  for identity in ['R09-endpoint-writes-before-window-trap','R10-right-endpoint-later-trap']:
   self.assertEqual(byid[identity]['expected_words'],[]);self.assertEqual(byid[identity]['final_bytes'],[5,6,30])
 def test_public_APIs_preserve_edit_and_parent_type_without_global_unification(self):
  with self.checked() as value:
   for name,expected in self.cases['api_literals'].items():self.assertEqual(value.api(name),expected)
   def root(name):
    fn=value.functions[name];parameter,kind=fn['parameters'][0]
    return kind,fn['access'][parameter]
   self.assertEqual(root('whole'),root('store_byte'));self.assertEqual(root('read_value'),root('observe'));self.assertNotEqual(root('whole'),root('read_value'))
   self.assertEqual(value.functions['whole']['access']['input'],'edit');self.assertEqual(value.functions['read_value']['access']['input'],'view')
 def test_both_routes_use_real_bytes_provider_and_helper_boundaries(self):
  with self.checked() as value:
   for entry in self.cases['entries']:
    for style in ['inline','shared']:
     with self.subTest(entry=entry,style=style):
      core,mapping=self.emit(value,entry,style);self.assertTrue(mapping)
      self.assertTrue(all(1<=r['core_line']<=len(core.splitlines()) for r in mapping))
      readonly_boundary(self,core,'first' if entry=='nullary' else 'observe')
      parts=procedures(core);crossing=False
      for caller,(_,types,body) in parts.items():
       for line in body:
        words=line.split()
        if len(words)>=3 and words[0]=='call' and words[1] in parts:
         targettypes=parts[words[1]][0];actual=words[2].split('[',1)[0]
         if types.get(actual)=='mutbytes' and 'bytes' in targettypes.values():crossing=True
      if entry!='nullary':
       self.assertTrue(crossing,'mutable caller did not cross a readonly Source helper frame')
 def test_readonly_helper_cannot_write_or_expose_escaping_descriptors(self):
  for row in self.cases['source_refusals']:
   if row['id'] in ('S02-readonly-Result-prototype-remains-excluded','S05-two-roots-one-function'):
    with self.checked(row['source']):pass
    continue
   with self.subTest(case=row['id']):
    with self.assertRaises(Diagnostic) as caught:
     with self.checked(row['source']):pass
    reviewed={'S01-readonly-helper-to-mutable-call':'S_VIEW','S04-return-descriptor':'S_TYPE','S06-readonly-caller-to-edit-helper':'S_VIEW'}
    self.assertEqual(caught.exception.code,reviewed.get(row['id'],row['proposed_code']))
 def test_fresh_writable_metadata_cannot_bind_readonly_prototype(self):
  for actor in self.cases['provider_admission_actors']:
   data=interface()
   for proc in data['procedures']:
    if proc['name']==actor['readonly_target']:proc['formals'][0]['ty']={'kind':'mutbytes'}
   with self.subTest(actor=actor['id']):
    with self.assertRaises(Diagnostic) as caught:
     with self.checked((HERE/actor['source']).read_text(),provider=HERE/'mutable-provider.vive',metadata=data):pass
    self.assertEqual(caught.exception.code,'S_LIBRARY')
 def test_forged_readonly_facts_admit_only_source_and_emit_unescalatable_adapter(self):
  # This does NOT mock or assert final Core admission. Root separately checks
  # actual mutable-provider Core rejection; these programs must never execute.
  for actor in self.cases['provider_admission_actors']:
   with self.subTest(actor=actor['id']),self.checked((HERE/actor['source']).read_text(),provider=HERE/'mutable-provider.vive',metadata=interface()) as value:
    self.assertEqual(value.api('probe')['functions']['probe']['access'],{'input':'edit'})
    for style in ['inline','shared']:
     core,mapping=self.emit(value,'probe',style);readonly_boundary(self,core,actor['readonly_target']);self.assertTrue(mapping)
 def test_old_S14_source_is_exact_explicit_adoption_only(self):
  adoption=json.loads((HERE/'ADOPTION.json').read_text());parent=json.loads((HERE.parent/'mutable-bytes/CASES.json').read_text());old=next(r for r in parent['source_refusals'] if r['id']=='S14-unused-readonly-root');new=adoption['cases'][0]
  self.assertEqual(new['source'],old['files']['source.vive']);self.assertEqual(new['historical_code'],old['proposed_code'])
  with self.checked(new['source']) as value:self.assertEqual(value.api('run')['profile'],'scalar-0-mutable-bytes')

if __name__=='__main__':unittest.main()
