"""Structural capsules from frozen manual facts; no producer/authority qualification."""
from copy import deepcopy
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from surface.tools import custody_observation as observation

HERE = Path(__file__).resolve().parents[1]/'context'
# Exact independent c00bef909345f799a6c2ec73f1ebfd8c8928f767 manual values,
# embedded because private paths are not a maintained test dependency.
MANUAL = json.loads(r'''{"sources":[{"id":"lease-prefix","proposed_logical_parse_label":"lease_prefix.vive","source_utf8":"module pattern_scope_local;\npub domain Byte = 0..63;\npub domain Code = 0..63;\npub domain Wide = 0..255;\ndomain Done = 0..0;\nresource Reader using close_reader;\nopen_reader() -> Result[Reader,Code];\nread_reader(edit h:Reader) -> Result[Byte,Code];\nclose_reader(take h:Reader) -> Result[Done,Code];\n\nworker(work_code:Code) -> Result[Byte,Code] {\n  marker := work_code;\n  using keep lease := open_reader();\n  Ok(v) := read_reader(lease) else { return Err(work_code); }\n  done := close_reader(lease)?;\n  return Ok(v);\n}\n\npub fallback_trap(wide:Wide) -> Result[Byte,Code] {\n  using keep h := open_reader();\n  Ok(v) := read_reader(h) else { return Err(Code(wide)); }\n  done := close_reader(h)?;\n  return Ok(v);\n}\n\npub run(work_code:Code) -> Result[Byte,Code] {\n  value := worker(work_code)?;\n  return Ok(value);\n}\n","bytes":808,"blob":"bf8fda7ff8a1a9338711f45113ec160016f559e1","actual_root":null,"requested_path":null,"canonical_entry":null,"actual_Graph_label":null},{"id":"lease-shadow","proposed_logical_parse_label":"lease_shadow.vive","source_utf8":"module pattern_scope_origin_shadow;\npub domain Byte = 0..63;\npub domain Code = 0..63;\ndomain Done = 0..0;\nresource Reader using close_reader;\nopen_reader() -> Result[Reader,Code];\nread_reader(edit h:Reader) -> Result[Byte,Code];\nclose_reader(take h:Reader) -> Result[Done,Code];\n\nworker(code:Code) -> Result[Byte,Code] {\n  using keep lease := open_reader();\n  Ok(v) := read_reader(lease) else { return Err(code); }\n  if true {\n    lease:Code := 0;\n    seen:Code := lease;\n  }\n  done := close_reader(lease)?;\n  return Ok(v);\n}\n\npub run(code:Code) -> Result[Byte,Code] { return worker(code); }\n","bytes":592,"blob":"e731133837f61d2b672e4a00dbf4071e9e46d08d","actual_root":null,"requested_path":null,"canonical_entry":null,"actual_Graph_label":null}],"records":[{"id":"P01-renamed-prefix-pattern","source_id":"lease-prefix","entry":"worker","selection":{"function":3,"function_span":[11,1,11,7],"statement":2,"head_span":[14,3,14,5]},"expected_facts":{"status":"collected-internal","function_return_requires":[],"loop":null,"name_resolution":{},"return_contract":{"Result":["Byte","Code"]},"domains":{"Byte":[0,63],"Code":[0,63]},"core_admission":"not-run","boundary":"Internal observation only; source/provider/compiler/query freshness and public reply budgets unbound.","site":{"function":{"file":"lease_prefix.vive","ordinal":3,"name_span":[11,1,11,7],"name":"worker"},"ordinal":2,"head_span":[14,3,14,5],"kind":"pattern_bind"},"live":[{"function":{"file":"lease_prefix.vive","ordinal":3,"name_span":[11,1,11,7],"name":"worker"},"ordinal":2,"name_span":[13,14,13,19],"name":"lease","type":"Reader","mode":null}],"bindings":[{"function":{"file":"lease_prefix.vive","ordinal":3,"name_span":[11,1,11,7],"name":"worker"},"ordinal":2,"name_span":[13,14,13,19],"name":"lease","type":"Reader","mode":null}],"trap_duty":[{"owner":{"function":{"file":"lease_prefix.vive","ordinal":3,"name_span":[11,1,11,7],"name":"worker"},"ordinal":2,"name_span":[13,14,13,19],"name":"lease","type":"Reader","mode":null},"action":"close_reader","authority":"owning-caller"}]},"expected_private_root":true,"reason":"New source and selector outside the old fixed eight-case receiver table; one scalar prefix shifts Binding/site ordinals and owner spelling changes."},{"id":"P02-renamed-prefix-fallback","source_id":"lease-prefix","entry":"worker","selection":{"function":3,"function_span":[11,1,11,7],"statement":3,"head_span":[14,38,14,44]},"expected_facts":{"status":"collected-internal","function_return_requires":[],"loop":null,"name_resolution":{},"return_contract":{"Result":["Byte","Code"]},"domains":{"Byte":[0,63],"Code":[0,63]},"core_admission":"not-run","boundary":"Internal observation only; source/provider/compiler/query freshness and public reply budgets unbound.","site":{"function":{"file":"lease_prefix.vive","ordinal":3,"name_span":[11,1,11,7],"name":"worker"},"ordinal":3,"head_span":[14,38,14,44],"kind":"return"},"live":[{"function":{"file":"lease_prefix.vive","ordinal":3,"name_span":[11,1,11,7],"name":"worker"},"ordinal":2,"name_span":[13,14,13,19],"name":"lease","type":"Reader","mode":null}],"bindings":[{"function":{"file":"lease_prefix.vive","ordinal":3,"name_span":[11,1,11,7],"name":"worker"},"ordinal":2,"name_span":[13,14,13,19],"name":"lease","type":"Reader","mode":null}],"trap_duty":[{"owner":{"function":{"file":"lease_prefix.vive","ordinal":3,"name_span":[11,1,11,7],"name":"worker"},"ordinal":2,"name_span":[13,14,13,19],"name":"lease","type":"Reader","mode":null},"action":"close_reader","authority":"owning-caller"}]},"expected_private_root":true,"reason":"New source and selector outside the old fixed eight-case receiver table; one scalar prefix shifts Binding/site ordinals and owner spelling changes."},{"id":"P03-renamed-prefix-settled","source_id":"lease-prefix","entry":"worker","selection":{"function":3,"function_span":[11,1,11,7],"statement":5,"head_span":[16,3,16,9]},"expected_facts":{"status":"collected-internal","function_return_requires":[],"loop":null,"name_resolution":{},"return_contract":{"Result":["Byte","Code"]},"domains":{"Byte":[0,63],"Code":[0,63]},"core_admission":"not-run","boundary":"Internal observation only; source/provider/compiler/query freshness and public reply budgets unbound.","site":{"function":{"file":"lease_prefix.vive","ordinal":3,"name_span":[11,1,11,7],"name":"worker"},"ordinal":5,"head_span":[16,3,16,9],"kind":"return"},"live":[],"bindings":[],"trap_duty":[]},"expected_private_root":true,"reason":"New source and selector outside the old fixed eight-case receiver table; one scalar prefix shifts Binding/site ordinals and owner spelling changes."},{"id":"P04-private-renamed-shadow","source_id":"lease-shadow","entry":"worker","selection":{"function":3,"function_span":[10,1,10,7],"statement":5,"head_span":[15,5,15,9]},"expected_facts":{"status":"collected-internal","function_return_requires":[],"loop":null,"name_resolution":{"lease":{"function":{"file":"lease_shadow.vive","ordinal":3,"name_span":[10,1,10,7],"name":"worker"},"ordinal":3,"name_span":[14,5,14,10],"name":"lease","type":"Code","mode":null}},"return_contract":{"Result":["Byte","Code"]},"domains":{"Byte":[0,63],"Code":[0,63]},"core_admission":"not-run","boundary":"Internal observation only; source/provider/compiler/query freshness and public reply budgets unbound.","site":{"function":{"file":"lease_shadow.vive","ordinal":3,"name_span":[10,1,10,7],"name":"worker"},"ordinal":5,"head_span":[15,5,15,9],"kind":"bind"},"live":[{"function":{"file":"lease_shadow.vive","ordinal":3,"name_span":[10,1,10,7],"name":"worker"},"ordinal":1,"name_span":[11,14,11,19],"name":"lease","type":"Reader","mode":null}],"bindings":[{"function":{"file":"lease_shadow.vive","ordinal":3,"name_span":[10,1,10,7],"name":"worker"},"ordinal":1,"name_span":[11,14,11,19],"name":"lease","type":"Reader","mode":null},{"function":{"file":"lease_shadow.vive","ordinal":3,"name_span":[10,1,10,7],"name":"worker"},"ordinal":3,"name_span":[14,5,14,10],"name":"lease","type":"Code","mode":null}],"trap_duty":[{"owner":{"function":{"file":"lease_shadow.vive","ordinal":3,"name_span":[10,1,10,7],"name":"worker"},"ordinal":1,"name_span":[11,14,11,19],"name":"lease","type":"Reader","mode":null},"action":"close_reader","authority":"owning-caller"}]},"expected_private_root":true,"reason":"The visible lease:Code is ordinal3; live Reader lease is ordinal1. Private worker plus public passthrough wrapper remains distinct from the old public run fixture."}]}''')
HISTORICAL = json.loads((HERE/'scope-origins/oracle.json').read_bytes())
HISTORICAL_W = json.loads((HERE/'scope-origins/captured/late/HEALTHY-W.json').read_bytes())['records'][0]['W']


def body_offsets(source, function):
    # Mechanical braces in these exact comment-free fixture bodies, not a
    # compiler-derived oracle or a new production Source parser.
    lines = source.splitlines(keepends=True)
    start = sum(map(len, lines[:function['name_span'][0]-1]))+function['name_span'][1]-1
    opening = source.index('{', start)
    depth = 0
    for offset in range(opening, len(source)):
        depth += (source[offset] == '{')-(source[offset] == '}')
        if depth == 0:
            return opening, offset+1
    raise AssertionError('frozen fixture body missing')


def cases():
    sources = {row['id']:row for row in MANUAL['sources']}
    for row in MANUAL['records']:
        source = sources[row['source_id']]
        fn = dict(file=source['proposed_logical_parse_label'], ordinal=row['selection']['function'],
                  name_span=row['selection']['function_span'], name=row['entry'])
        yield row['id'], source['source_utf8'], fn, row['selection'], row['expected_facts']
    for row in HISTORICAL['positives']:
        fixture = HISTORICAL['fixtures'][row['fixture']]
        source = (HERE/'scope-origins'/fixture['source_file']).read_text()
        fn = fixture['functions'][row['id'].split('/')[1]]
        selected = row['selection']
        selector = dict(function=selected['function_ordinal'], function_span=selected['function_span'],
                        statement=selected['statement_ordinal'], head_span=selected['head_span'])
        yield row['id'], source, fn, selector, row['expected']


class CustodyObservations(unittest.TestCase):
    def setUp(self):
        process = patch('subprocess.Popen', side_effect=AssertionError('unexpected process'))
        process.start(); self.addCleanup(process.stop)
        self.case = next(cases())

    def capsule(self, case=None):
        _, source, fn, selector, facts = case or self.case
        header = {k:deepcopy(v) for k,v in HISTORICAL_W.items() if k != 'result'}
        dependencies = deepcopy(HISTORICAL_W['result']['dependencies'])
        dependencies['selection'] = deepcopy(selector)
        dependencies['origins']['parse_source_name'] = fn['file']
        # Synthetic component envelopes; actual new-source paths/full W remain
        # unselected. Expected metadata is independent of received bytes.
        result = dict(status='collected-internal-captured-bridge', facts=deepcopy(facts),
            dependencies=deepcopy(dependencies), query_admission='checked-provider-observations',
            core_admission='not-run', public_basis=False)
        args = dict(expected_header=header, expected_dependencies=dependencies,
            function=deepcopy(fn), selection=deepcopy(selector), source=source,
            body_offsets=body_offsets(source, fn), returncode=0, stderr=b'')
        return args, {**deepcopy(header), 'result':result}

    def receive(self, args, value=None, *, wire=None):
        if wire is None:
            wire = json.dumps(value, ensure_ascii=False, separators=(',', ':')).encode()+b'\n'
        return observation.receive_observation(**args, stdout=wire)

    def test_four_new_manual_and_twenty_nine_historical_facts_remain_exact(self):
        rows = list(cases()); self.assertEqual(len(rows), 33)
        for case in rows:
            with self.subTest(case=case[0]):
                args, value = self.capsule(case)
                facts = self.receive(args, value)
                self.assertEqual(facts, case[4]); self.assertIsNot(facts, case[4])
                facts['domains']['changed-by-reader'] = [-1,1]
                self.assertNotIn('changed-by-reader', self.receive(args, value)['domains'])

    def test_wire_budget_precedes_json_and_transport_types_are_exact(self):
        args, value = self.capsule()
        wire = json.dumps(value, separators=(',', ':')).encode()+b'\n'
        boundary = wire[:-1]+b' '*(16384-len(wire))+b'\n'
        self.assertEqual(self.receive(args, wire=boundary), self.case[4])
        with self.assertRaisesRegex(observation.ObservationError, 'wire-budget'):
            self.receive(args, wire=boundary+b'\xff')
        for changes in (dict(returncode=True),dict(returncode=1),dict(stderr=''),dict(stderr=b'error')):
            with self.subTest(changes=changes), self.assertRaises(observation.ObservationError):
                self.receive({**args, **changes}, value)
        for raw in (wire[:-1], wire+b'\n', b'\xff\n', bytearray(wire), wire.decode(), b'{}\n'):
            with self.subTest(raw_type=type(raw)), self.assertRaises(observation.ObservationError):
                self.receive(args, wire=raw)
        self.assertEqual(self.receive(args, value), self.case[4])

    def test_json_duplicate_float_nonfinite_and_extra_outer_data_refuse(self):
        args, value = self.capsule()
        wire = json.dumps(value, separators=(',', ':')).encode()+b'\n'
        corrupt = [wire.replace(b'"configured_members":43', b'"configured_members":43,"configured_members":43'),
            wire.replace(b'"configured_members":43', b'"configured_members":43.0'),
            wire.replace(b'"configured_members":43', b'"configured_members":NaN'),
            wire.replace(b'"configured_members":43', b'"configured_members":Infinity'),
            wire[:-1]+b' {}\n']
        for raw in corrupt:
            self.assertNotEqual(raw, wire)
            with self.subTest(raw=raw[:90]), self.assertRaises(observation.ObservationError):
                self.receive(args, wire=raw)

    def test_complete_header_result_and_dependencies_refuse_every_corruption(self):
        args, good = self.capsule()
        def checks(value):
            with self.assertRaises(observation.ObservationError): self.receive(args, value)
            self.assertEqual(self.receive(args, good), self.case[4])
        mutations = [lambda w:w.update(extra=True), lambda w:w.pop('runtime'),
            lambda w:w['runtime'].update(isolated=True),lambda w:w.update(configured_members=42),
            lambda w:w['loaded_members'].reverse(), lambda w:w['result'].update(public_basis=0),
            lambda w:w['result'].update(extra='leak'), lambda w:w['result'].update(status='source-rejected'),
            lambda w:w['result'].update(query_admission='unchecked'),
            lambda w:w['result'].update(core_admission='passed'),
            lambda w:w['result']['dependencies']['provider']['files'].pop(),
            lambda w:w['result']['dependencies'].update(unknown='offered'),
            lambda w:w['result']['dependencies']['query'].update(checked_queries=True)]
        for mutate in mutations:
            value = deepcopy(good); mutate(value); checks(value)

    def test_closed_fact_records_source_names_and_selected_site_refuse(self):
        args, good = self.capsule()
        mutations = [lambda f:f.pop('boundary'),lambda f:f.update(extra='leak'),
            lambda f:f.update(status='available'),lambda f:f.update(core_admission='passed'),
            lambda f:f.update(boundary='authenticated'),lambda f:f['site'].update(extra=True),
            lambda f:f['site'].update(ordinal=True),lambda f:f['site'].update(head_span=[14,3,14,4]),
            lambda f:f['site']['function'].update(name='other'),
            lambda f:f['site']['function'].update(file='alias.vive'),
            lambda f:f['bindings'][0].update(name='h'),
            lambda f:f['bindings'][0].update(name_span=[13,14,13,18]),
            lambda f:f['bindings'][0].update(mode='invented'),
            lambda f:f['bindings'][0].update(type=42)]
        for mutate in mutations:
            value=deepcopy(good); mutate(value['result']['facts'])
            with self.assertRaises(observation.ObservationError): self.receive(args,value)
        with self.assertRaises(observation.ObservationError):
            self.receive({**args,'body_offsets':(args['body_offsets'][0],args['body_offsets'][0]+1)},good)
        self.assertEqual(self.receive(args,good),self.case[4])

    def test_exact_shared_refs_distinct_shadow_ids_and_first_use_order(self):
        args,good=self.capsule(list(cases())[3])
        mutations=[lambda f:f['bindings'].reverse(),lambda f:f['bindings'].append(deepcopy(f['bindings'][0])),
            lambda f:f['live'][0].update(type='Code'),lambda f:f['live'].append(deepcopy(f['live'][0])),
            lambda f:f['trap_duty'][0]['owner'].update(ordinal=9),
            lambda f:f['name_resolution'].update(lease=deepcopy(f['live'][0])),
            lambda f:f['bindings'][1].update(ordinal=f['bindings'][0]['ordinal']),
            lambda f:f['name_resolution'].update(other=deepcopy(f['bindings'][1])),
            lambda f:f.update(function_return_requires=[{**f['live'][0],'ordinal':99}])]
        for mutate in mutations:
            value=deepcopy(good); mutate(value['result']['facts'])
            with self.assertRaises(observation.ObservationError): self.receive(args,value)
            self.assertEqual(self.receive(args,good),list(cases())[3][4])

    def test_full_contract_objects_and_integer_domain_maps_are_preserved(self):
        args,value=self.capsule()
        facts=value['result']['facts']
        facts['return_contract']={'Future':{'ordered':[True,None,-9,{'name':'type'}]}}
        facts['domains']['Future']=[-9,2**90]
        self.assertEqual(self.receive(args,value)['return_contract'],facts['return_contract'])
        self.assertEqual(self.receive(args,value)['domains'],facts['domains'])
        for field,bad in [('return_contract',[]),('return_contract',True),('domains',{'A':[True,4]}),
                          ('domains',{'A':[5,4]}),('domains',{'A':[0]})]:
            changed=deepcopy(value);changed['result']['facts'][field]=bad
            with self.assertRaises(observation.ObservationError):self.receive(args,changed)

    def test_historical_active_empty_loop_null_and_retained_input_stay_distinct(self):
        manual=json.loads((HERE/'custody/oracle.json').read_bytes())
        source='\n'.join(manual['fixtures']['client.vive'])+'\n'
        for name,site_id,kind in [('idle','idle-while-continue','continue'),
                                  ('idle','idle-return','return'),('relay','relay-return','return')]:
            declared=manual['functions'][name]; selected=manual['selections'][site_id]
            function=dict(file='client.vive',ordinal=declared['ordinal'],name_span=declared['name_span'],name=name)
            selector=dict(function=function['ordinal'],function_span=function['name_span'],
                          statement=selected['statement'],head_span=selected['head_span'])
            facts=dict(status='collected-internal',site=dict(function=function,ordinal=selector['statement'],
                head_span=selector['head_span'],kind=kind),live=[],function_return_requires=[],loop=None,
                bindings=[],trap_duty=[],name_resolution={},return_contract={'Result':['Total','Code']},
                domains={'Total':[0,255],'Code':[0,63]},core_admission='not-run',
                boundary='Internal observation only; source/provider/compiler/query freshness and public reply budgets unbound.')
            if site_id=='idle-while-continue':
                facts['loop']=dict(site=dict(function=function,ordinal=1,head_span=[45,5,45,10],kind='while'),
                                   kind='while',entry_requires=[])
            elif name=='relay':
                owner=dict(function=function,ordinal=0,name_span=[51,12,51,13],name='h',type='Reader',mode='edit')
                facts.update(bindings=[owner],live=[owner],function_return_requires=[owner],
                    trap_duty=[dict(owner=owner,action='retain-to-caller',authority='retained-input')])
            case=(site_id,source,function,selector,facts)
            args,value=self.capsule(case)
            with self.subTest(case=site_id):
                result=self.receive(args,value)
                self.assertEqual(result,facts)
                if site_id=='idle-while-continue':
                    self.assertIsNotNone(result['loop']);self.assertEqual(result['loop']['entry_requires'],[])
                    bad=deepcopy(value);bad['result']['facts']['loop']['kind']='for'
                    with self.assertRaises(observation.ObservationError):self.receive(args,bad)
                elif site_id=='idle-return':self.assertIsNone(result['loop'])

    # Additive after Root's binding-limit review. These are structural-only
    # capsules, not admitted Source, ownership, provider or runtime evidence.
    def binding_count_capsule(self, count):
        names='abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
        source='f(){\n'+''.join(name+';\n' for name in names[:count])+'}\n'
        function=dict(file='x',ordinal=0,name_span=[1,1,1,2],name='f')
        selector=dict(function=0,function_span=[1,1,1,2],statement=0,head_span=[2,1,2,2])
        rows=[dict(function=deepcopy(function),ordinal=i,name_span=[i+2,1,i+2,2],
                   name=name,type='T',mode=None) for i,name in enumerate(names[:count])]
        facts=dict(status='collected-internal',site=dict(function=function,ordinal=0,
            head_span=[2,1,2,2],kind='bind'),live=[],function_return_requires=deepcopy(rows),
            loop=None,bindings=rows,trap_duty=[],name_resolution={},return_contract='T',domains={},
            core_admission='not-run',boundary='Internal observation only; source/provider/compiler/query freshness and public reply budgets unbound.')
        header={k:deepcopy(v) for k,v in HISTORICAL_W.items() if k!='result'}
        # Complete synthetic expectations, deliberately not an actual 43-map
        # dependency envelope; the historical outer header remains unchanged.
        dependencies=dict(component='structural-only binding-count control',selection=selector)
        args=dict(expected_header=header,expected_dependencies=dependencies,function=function,
            selection=selector,source=source,body_offsets=body_offsets(source,function),returncode=0,stderr=b'')
        value={**deepcopy(header),'result':dict(status='collected-internal-captured-bridge',
            facts=facts,dependencies=deepcopy(dependencies),query_admission='checked-provider-observations',
            core_admission='not-run',public_basis=False)}
        return args,value

    def test_additive_thirty_two_vs_thirty_three_bindings_below_wire_cap(self):
        for count in (32,33):
            args,value=self.binding_count_capsule(count)
            wire=json.dumps(value,separators=(',',':')).encode()+b'\n'
            self.assertLessEqual(len(wire),16384)
            with self.subTest(count=count,wire_bytes=len(wire)):
                if count==32:
                    self.assertEqual(self.receive(args,wire=wire),value['result']['facts'])
                else:
                    with self.assertRaisesRegex(observation.ObservationError,'binding-budget'):
                        self.receive(args,wire=wire)

    def test_additive_selected_lower_and_zero_binding_limits(self):
        for index,limit in ((0,1),(2,0),(3,2)):
            args,value=self.capsule(list(cases())[index])
            expected=value['result']['facts']
            self.assertEqual(self.receive({**args,'max_bindings':limit},value),expected)
            if limit:
                with self.assertRaisesRegex(observation.ObservationError,'binding-budget'):
                    self.receive({**args,'max_bindings':limit-1},value)

    def test_additive_binding_limit_types_and_hard_ceiling_refuse(self):
        args,value=self.capsule(list(cases())[2])
        for limit in (True,False,-1,33,1.0,None):
            with self.subTest(limit=limit), self.assertRaisesRegex(observation.ObservationError,'binding-limit'):
                self.receive({**args,'max_bindings':limit},value)


if __name__ == '__main__':
    unittest.main()
