"""Actual captured checker/facts against the independently frozen Source oracle.

The compiler inputs are explicit published Git objects, not discovered imports.
The provider declaration input remains synthetic; no Core/native process runs.
"""
import base64
from copy import deepcopy
import json
import subprocess

from surface.tests.component.custody_support import ORACLE, SOURCE, PROVIDER, reader_interface
from surface.tests.component.test_captured_loader import ROOT, WorkerFixture, blob

BASE = '80f26bfb8033e367f12ff4247b03d3bd09d3458b'
PROBE = 'ba30bab3c28b5de939dc9f1499f860cd6c4e87e9:surface/tests/context/captured-compiler/'


def captured_checker():
    inventory = json.loads(subprocess.check_output(['git', 'show', PROBE + 'compiler-inventory.json'], cwd=ROOT))
    profile = dict(schema='vive-captured-profile/1', namespaces=inventory['namespaces'],
                   members=[], entrypoint='surface.tools.captured_probe')
    bundle = dict(schema='vive-captured-bundle/1', members=[])
    for row in inventory['members']:
        # No -w and no workspace mutation: retain the exact named Git bytes.
        raw = subprocess.run(['git','show',BASE+':'+row['path']], cwd=ROOT,
                             capture_output=True, check=True).stdout
        approved = subprocess.run(['git','rev-parse',BASE+':'+row['path']], cwd=ROOT,
                                  capture_output=True, check=True).stdout.decode().strip()
        profile['members'].append(dict(row, blob=approved))
        bundle['members'].append(dict(module=row['module'], source_b64=base64.b64encode(raw).decode()))
    adapter = subprocess.check_output(['git', 'show', PROBE + 'checker_probe.py'], cwd=ROOT)
    profile['members'].append(dict(module='surface.tools.captured_probe',
        path='surface/tools/captured_probe.py', package=False, blob=blob(adapter)))
    bundle['members'].append(dict(module='surface.tools.captured_probe',
                                 source_b64=base64.b64encode(adapter).decode()))
    return profile, bundle


class CapturedChecker(WorkerFixture):
    @classmethod
    def setUpClass(cls):
        cls.profile, cls.bundle = captured_checker()

    def setUp(self):
        super().setUp()
        self.path = self.directory.resolve()/'client.vive'
        self.path.write_text(SOURCE)

    def request(self, name='open-ok', retained=False):
        selected = ORACLE['selections'][name]
        function = ORACLE['functions'][selected['function']]
        return dict(entry=str(self.path), provider=str(PROVIDER), anchor=str(self.directory),
                    provider_kind='synthetic-source-only-test-input', interface=reader_interface(retained),
                    selection=dict(function=function['ordinal'], function_span=function['name_span'],
                                   statement=selected['statement'], head_span=selected['head_span']))

    def binding(self, label):
        row = ORACLE['bindings'][label]; function = ORACLE['functions'][row['function']]
        return dict(function=dict(file=str(self.path), ordinal=function['ordinal'],
                    name_span=function['name_span'], name=row['function']), ordinal=row['ordinal'],
                    name_span=row['span'], name=row['name'], type=row['type'],
                    mode='edit' if row.get('role')=='edit-input' else None)

    def selected_site(self, name):
        row = ORACLE['selections'][name]; function = ORACLE['functions'][row['function']]
        # Literal authored statement forms, independent of the returned model.
        kinds = {'open-err':'return', 'open-ok':'bind', 'count-preheader':'for',
                 'shadow-continue':'continue', 'read-err-retained':'match',
                 'read-ok-retained':'assign', 'close-ok-consumed':'return',
                 'close-err-consumed':'return', 'idle-preheader':'for',
                 'idle-while-continue':'continue', 'idle-return':'return', 'relay-return':'return'}
        return dict(function=dict(file=str(self.path), ordinal=function['ordinal'],
                    name_span=function['name_span'], name=row['function']),
                    ordinal=row['statement'], head_span=row['head_span'], kind=kinds[name])

    def facts(self, name):
        reply = self.invoke(self.profile, self.bundle, request=self.request(name))
        self.assertEqual(reply['status'], 'ok', reply)
        result = reply['result']
        self.assertEqual(result['status'], 'collected-internal-source-only', result)
        self.assertEqual(result['provider_metadata'], 'synthetic-source-only-test-input')
        self.assertEqual(result['query'], 'not-run')
        facts = result['facts']
        self.assertEqual(facts['core_admission'], 'not-run')
        self.assertNotIn('custody_basis', facts)
        self.assertEqual(reply['configured_members'], 35)
        self.assertEqual(facts['site'], self.selected_site(name))
        return facts

    def test_all_eleven_frozen_entry_states_through_actual_captured_checker(self):
        for case in ORACLE['accepted']:
            with self.subTest(case=case['id']):
                facts = self.facts(case['select'])
                self.assertEqual(facts['live'], [self.binding(k) for k in case['live']])
                self.assertEqual(facts['function_return_requires'],
                                 [self.binding(k) for k in case.get('function_return_requires', [])])
                if case['loop'] is None:
                    self.assertIsNone(facts['loop'])
                else:
                    loop = ORACLE['loops'][case['loop']]
                    self.assertEqual(facts['loop']['kind'], loop['kind'])
                    function = ORACLE['functions'][loop['function']]
                    self.assertEqual(facts['loop']['site'], dict(
                        function=dict(file=str(self.path), ordinal=function['ordinal'],
                                      name_span=function['name_span'], name=loop['function']),
                        ordinal=loop['statement'], head_span=loop['head_span'], kind=loop['kind']))
                    self.assertEqual(facts['loop']['entry_requires'],
                                     [self.binding(k) for k in loop['entry_requires']])
                for name, label in case.get('name_resolution', {}).items():
                    self.assertEqual(facts['name_resolution'][name], self.binding(label))
                if 'trap_duty' in case:
                    self.assertEqual(len(facts['trap_duty']), len(case['trap_duty']))
                    for actual, expected in zip(facts['trap_duty'], case['trap_duty']):
                        self.assertEqual(actual['owner'], self.binding(expected['owner']))
                        self.assertEqual(actual['action'], expected['action'])
                        if 'authority' in expected:
                            self.assertEqual(actual['authority'], expected['authority'])

    def test_three_frozen_semantic_refusals_remain_checking_failures(self):
        for name in ('R01','R02','R03'):
            case = next(row for row in ORACLE['refused'] if row['id']==name)
            lines = list(ORACLE['fixtures']['client.vive']); mutation = case['mutate']
            if 'insert_before_line' in mutation: lines.insert(mutation['insert_before_line']-1, mutation['text'])
            elif 'replace_line' in mutation: lines[mutation['replace_line']-1] = mutation['text']
            else:
                old, new = mutation['all_source_occurrences']; lines = [line.replace(old,new) for line in lines]
            self.path.write_text('\n'.join(lines)+'\n')
            reply = self.invoke(self.profile, self.bundle, request=self.request(retained=name=='R02'))
            with self.subTest(case=name):
                self.assertEqual(reply['result'], dict(status='source-rejected', code=case['expected_code']))

    def test_marked_origin_stays_explicitly_unavailable(self):
        case = ORACLE['ambiguous_origin'][0]
        self.path.write_text('\n'.join([*ORACLE['fixtures']['client.vive'][:10], *case['tail_lines']])+'\n')
        request = self.request(); selection = case['select']
        request['selection'] = dict(function=selection['function_ordinal'], function_span=selection['function_name_span'],
                                    statement=selection['statement'], head_span=selection['head_span'])
        reply = self.invoke(self.profile, self.bundle, request=request)
        self.assertEqual(reply['result'], dict(status='unavailable', reason='ambiguous-origin'))

    def test_missing_declared_checker_member_cannot_use_the_checkout(self):
        profile, bundle = captured_checker()
        profile['members'] = [r for r in profile['members'] if r['module']!='surface.compiler.ownership']
        bundle['members'] = [r for r in bundle['members'] if r['module']!='surface.compiler.ownership']
        self.unavailable(profile, bundle, 'undeclared-import', request=self.request())

    def test_wrong_selected_identity_is_detected_with_unchanged_owner_facts(self):
        baseline = self.facts('close-ok-consumed')
        profile, bundle = deepcopy((self.profile, self.bundle))
        name = 'surface.compiler.custody_facts'
        row = next(r for r in bundle['members'] if r['module']==name)
        source = base64.b64decode(row['source_b64'])
        self.assertEqual(source.count(b'    return result\n'), 1)
        source = source.replace(b'    return result\n',
            b"    result['site']['ordinal'] += 1\n    return result\n")
        row['source_b64'] = base64.b64encode(source).decode()
        next(r for r in profile['members'] if r['module']==name)['blob'] = blob(source)
        # This is a deliberately different approved fault installation. Its
        # custody facts still match; the independent full selected site must not.
        reply = self.invoke(profile, bundle, request=self.request('close-ok-consumed'))
        self.assertEqual(reply['status'], 'ok')
        self.assertEqual(reply['result']['status'], 'collected-internal-source-only')
        faulted = reply['result']['facts']
        self.assertEqual({k:v for k,v in faulted.items() if k!='site'},
                         {k:v for k,v in baseline.items() if k!='site'})
        self.assertEqual(faulted['site']['ordinal'], baseline['site']['ordinal']+1)
        with self.assertRaises(AssertionError):
            self.assertEqual(faulted['site'], self.selected_site('close-ok-consumed'))

    def test_collector_budgets_keep_unavailable_distinct_from_empty_facts(self):
        for name, limits in [('shadow-continue',dict(max_bindings=1)), ('open-ok',dict(max_walk_entries=0))]:
            request = self.request(name); request['limits'] = limits
            reply = self.invoke(self.profile, self.bundle, request=request)
            with self.subTest(name=name):
                self.assertEqual(reply['result'], dict(status='unavailable', reason='unavailable-budget'))
