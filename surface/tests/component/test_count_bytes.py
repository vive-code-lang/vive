"""Source/synthetic Count x Bytes checks; no Core/query/runtime qualification.

Root must freeze the independent assessment cases at PACKET before running.
The Core interface comes from the existing helper-window component fixture.
"""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export, load
from surface.tests.structured_support import count_nodes
from surface.tests.component.test_helper_windows import checked as checked_bytes
from surface.tests.unit.test_count_iteration import source_group, host_library

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/count-iteration/bytes/cases.json'
ADOPTION = ROOT / 'surface/tests/count-iteration/bytes/adoption.json'
OLD = ROOT / 'surface/tests/count-iteration'
NORMAL = 'readonly-bytes'


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('frozen source edit must match exactly once: ' + old)
    return text.replace(old, new)


class CountBytes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.packet = json.loads(PACKET.read_text())
        cls.programs = {row['id']: row for row in cls.packet['use_programs']}
        cls.sources = {name: cls.packet['prefix'] + row['body']
                       for name, row in cls.programs.items()}

    def refused(self, code, operation):
        with self.assertRaises(Diagnostic) as caught:
            operation()
        self.assertEqual(caught.exception.code, code)

    def test_complete_source_admits_an_unused_view(self):
        self.assertTrue(count_nodes(checked_bytes(self.sources['U01'])))
        cases = json.loads((OLD / 'rejections.json').read_text())['cases']
        row = next(r for r in cases if r['id'] == 'builtin-Bytes-unused-helper')
        self.assertFalse(source_group(row['files']).observation['resources'])

    def test_unused_host_and_nonparameter_view_positions_stay_excluded(self):
        additions = [
            'unused(view root:host Order)->Bool{return true;}',
            'unused(view root:Bytes)->Bytes{return root;}',
            'sum Box { Saved(Bytes) }',
            'unused(view root:Bytes)->Bool{saved:Bytes:=root;return true;}',
            'unused(view root:Words)->Bool{return true;}',
            'unused()->Words{return 0;}',
            'sum WordBox { Saved(Words) }',
            'unused()->Bool{saved:Words:=0;return true;}',
            'unused(input:Result[Bytes,Count])->Bool{return true;}',
            'unused()->Result[Count,Words]{return Ok(0);}',
        ]
        for addition in additions:
            with self.subTest(source=addition):
                self.refused('S_VIEW', lambda: checked_bytes(self.sources['U01'] + addition))

    def test_control_profile_checks_count_before_provider(self):
        text = self.sources['U01'] + 'resource Pending;'
        scalar_count = ('module control; domain N=0..4; resource Pending;'
                        'pub run(n:N)->N{for i in 0..n {}return n;}')
        self.refused('S_UNSUPPORTED', lambda: check(scalar_count, source_profile='control'))
        self.refused('S_OPERATION', lambda: checked_bytes(text))

    def test_four_source_programs_preserve_semantic_apis_and_both_emit_routes(self):
        self.assertEqual(set(self.programs), {'U01', 'U02', 'U03', 'U04'})
        histories = [(name, row['id']) for name, program in self.programs.items()
                     for row in program['observations']]
        self.assertEqual(len(histories), 7)
        self.assertEqual(len(set(histories)), 7)
        for name, row in self.programs.items():
            with self.subTest(program=name):
                value = checked_bytes(self.sources[name])
                self.assertFalse(value.observation['resources'])
                self.assertEqual(value.api('run')['profile'], row['proposed']['selected_api_profile'])
                # An independently simple body checks only the declared API.
                # This is not a semantic while control or runtime oracle.
                header = row['body'].split('{', 1)[0]
                contract = checked_bytes(self.packet['prefix'] + header + '{return Ok(0);}\n')
                self.assertEqual(value.api(), contract.api())
                self.assertEqual(value.api('run'), contract.api('run'))
                loop, = count_nodes(value)
                self.assertEqual(loop['name']['text'], 'i')
                self.assertIn(['n', 'Count'], value.functions['run']['parameters'])
                for strategy in ('inline', 'shared'):
                    with self.subTest(strategy=strategy):
                        core, mapping = export(value, 'run', calls=strategy)
                        self.assertTrue(core)
                        self.assertTrue(mapping)

    def test_endpoint_write_and_shadowed_index_write_are_distinct(self):
        for name, old, new in [('U02', 'n=0;', 'i=0;'), ('U03', 'i:Count:=0;', '')]:
            with self.subTest(program=name):
                checked_bytes(self.sources[name])
                self.refused('S_CONTROL', lambda: checked_bytes(replace_once(self.sources[name], old, new)))

    def test_ten_exact_refusal_recipes(self):
        self.assertEqual([row['id'] for row in self.packet['refusals']],
                         ['R%02d' % i for i in range(1, 11)])
        for row in self.packet['refusals']:
            source = self.sources[row['base']]
            if 'replace' in row:
                source = replace_once(source, **row['replace'])
            source += row.get('append', '')
            with self.subTest(refusal=row['id']):
                if row['id']=='R03':
                    checked_bytes(source)
                elif row['id']=='R04':
                    adoption=json.loads((ROOT/'surface/tests/libraries/byte-reborrows/ADOPTION.json').read_text())
                    adopted=next(r for r in adoption['cases'] if r['id']=='CountBytes-R04')
                    self.assertEqual(source,adopted['source']);self.assertEqual(row['proposed']['code'],adopted['historical_code'])
                    self.assertEqual(checked_bytes(source).api('run')['profile'],'scalar-0-readonly-bytes')
                else:self.refused(row['proposed']['code'], lambda: checked_bytes(source))

    def test_zero_trip_duplicate_index_and_recursion_stay_refused(self):
        source = replace_once(self.sources['U01'], 'for i in 0..n {',
                              'for i in 0..Count(0) { i:Count:=0;')
        self.refused('S_DUPLICATE', lambda: checked_bytes(source))
        source = self.sources['U01'] + 'unused(n:Count)->Count{return unused(n);}\n'
        self.refused('S_UNSUPPORTED', lambda: checked_bytes(source))

    def test_record_while_api_preserved_without_duplicating_sixteen_goldens(self):
        base = ROOT / self.packet['record_client_reuse']['source_base']
        original = base.read_text()
        source = original
        for edit in self.packet['record_client_reuse']['edits_each_exactly_once']:
            source = replace_once(source, **edit)
        before, after = checked_bytes(original), checked_bytes(source)
        self.assertFalse(after.observation['resources'])
        self.assertEqual(before.api(), after.api())
        for entry in ('run', 'probe'):
            self.assertEqual(before.api(entry), after.api(entry))
        # This checks interfaces only. B01-B16 execution belongs to the runtime
        # producer; expected outputs are not copied/generated in this module.

    def test_explicit_historical_adoption_and_unchanged_import_neighbors(self):
        original = json.loads((OLD / 'rejections.json').read_text())
        self.assertEqual(len(original['cases']), 35)
        adoption = json.loads(ADOPTION.read_text())
        self.assertEqual(len(adoption['cases']), 1)
        selected = adoption['cases'][0]
        self.assertEqual(selected['packet'], 'surface/tests/count-iteration/rejections.json')
        self.assertEqual(selected['id'], 'builtin-Bytes-unused-helper')
        row = next(row for row in original['cases'] if row['id'] == selected['id'])
        self.assertEqual(selected['historical'], row['expected'])
        self.assertEqual(selected['normal'], {'status': 'checked'})
        self.assertEqual(selected['raw_CONTROL'], {'status': 'rejected', 'code': 'S_UNSUPPORTED'})
        value = source_group(row['files'])
        self.assertFalse(value.observation['resources'])
        self.assertEqual(value.api('run')['profile'], 'scalar-0')
        self.refused('S_UNSUPPORTED', lambda: source_group(row['files'], profile='control'))
        for name in self.packet['historical_adoption']['preserve_S_VIEW']:
            row = next(row for row in original['cases'] if row['id'] == name)
            with self.subTest(historical=name):
                self.assertEqual(row['expected'], {'status': 'rejected', 'code': 'S_VIEW'})
                if name == 'builtin-Words-unused-helper':
                    # #399 explicitly adopts this old normal-only refusal.
                    source_group(row['files'])
                    self.refused('S_UNSUPPORTED', lambda: source_group(
                        row['files'], profile='control'))
                else:
                    self.refused('S_VIEW', lambda: source_group(row['files']))

    def test_existing_scalar_host_nominal_and_resource_profiles_remain(self):
        packet = json.loads((OLD / 'cases.json').read_text())
        scalar = check((OLD / 'program.vive').read_text(), source_profile=NORMAL)
        self.assertFalse(scalar.observation['resources'])
        self.assertEqual(scalar.api(), packet['public_contract']['full_legacy_API'])
        nominal = next(row for row in packet['additional_programs'] if row['id'] == 'nominal-Bytes-Words')
        self.assertEqual(source_group(nominal['files']).api(), source_group(nominal['control_files']).api())
        host = packet['host_diagnostic']
        self.assertEqual(source_group(host['files'], host_library()).api(),
                         source_group(host['control_files'], host_library()).api())
        owner = ROOT / 'surface/tests/resources/count-iteration/legacy/candidate.vive'
        with self.assertRaises(Diagnostic) as caught:
            load(owner)
        self.assertEqual(caught.exception.code, 'S_LIBRARY')


if __name__ == '__main__':
    unittest.main()
