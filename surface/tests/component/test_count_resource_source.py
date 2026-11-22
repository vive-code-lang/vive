"""R1 Source checks against frozen cases and recorded provider metadata.

The metadata is an input fixture from the preimplementation while baseline.
These tests execute no Core query, Reference program or native product.
"""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, load, parse
from surface.tests.structured_support import count_nodes, project


ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/resources/count-iteration'
RECEIPT = ROOT / 'docs/research/results/surface-count-resource/prerequisites.json.gz'


class CountResourceSource(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.receipt = json.loads(gzip.decompress(RECEIPT.read_bytes()))
        cls.snapshots = {row['label']: json.loads(row['stdout']) for row in cls.receipt['commands']
                         if row['label'].endswith('-provider-snapshot')}

    def library(self, label='legacy', path=None):
        provider = path or PACKET / 'preserved/provider.vive'
        return Provider.for_source(provider, deepcopy(self.snapshots[label + '-provider-snapshot']['interface']))

    def checked_files(self, files, library):
        return project(files, library)

    def test_candidate_and_independent_while_APIs_preserve_exact_custody(self):
        sources = [
            ('legacy/candidate.vive', 'preserved/while.vive'),
            ('bound/candidate.vive', 'bound/while.vive'),
            *[(f'additional/{name}/candidate.vive', f'additional/{name}/while.vive')
              for name in ('scalar-overflow', 'owning-zero-exit', 'nested')],
            *[(f'acquirers/{name}/candidate.vive', f'acquirers/{name}/while.vive')
              for name in ('top-level', 'after-loop')],
        ]
        for candidate, control in sources:
            with self.subTest(candidate=candidate):
                checked = load(PACKET / candidate, self.library())
                while_checked = load(PACKET / control, self.library())
                self.assertTrue(count_nodes(checked))
                self.assertEqual(checked.api(), while_checked.api())

    def test_count_ownership_follows_call_modes_and_loop_edges(self):
        packets = [PACKET / 'rejections/cases.json', PACKET / 'acquirers/refusals.json']
        adopted = {c['id']: c for c in json.loads((PACKET / 'scopes/adoption.json').read_text())['cases']
                   if c['packet'] == 'surface/tests/resources/count-iteration/rejections/cases.json'}
        self.assertEqual([len(json.loads(p.read_text())['cases']) for p in packets], [36, 6])
        for packet in packets:
            for case in json.loads(packet.read_text())['cases']:
                with self.subTest(case=case['id']):
                    if case['id'] == 'owning-sum':
                        # Preliminary same-family shape admission now permits
                        # this unused declaration; it grants no loop call.
                        adoption = json.loads((PACKET.parent/'iteration-local-transitions/ADOPTION.json').read_text())
                        self.assertEqual(adoption['id'], case['id'])
                        self.assertEqual(case['intended_R1'], adoption['historical'])
                        checked = self.checked_files(case['files'], self.library())
                        self.assertTrue(count_nodes(checked))
                        self.assertEqual(checked.api('run')['functions']['run']['result'], 'Report')
                        continue
                    if case['id'] == 'acquire-without-entry-owner-in-loop':
                        # Named all-scalar iteration outcomes separately adopt
                        # this exact old source; preserve its original forecast.
                        adoption = json.loads((PACKET.parent/'iteration-local-outcomes/NEGATIVES.json').read_text())['additive_adoption']
                        self.assertEqual(adoption['historical_path'],
                            'surface/tests/resources/count-iteration/rejections/cases.json')
                        self.assertEqual(adoption['id'],case['id'])
                        self.assertEqual(case['intended_R1'],{'status':'rejected','code':'S_RESOURCE'})
                        checked = self.checked_files(case['files'],self.library())
                        self.assertTrue(count_nodes(checked))
                        self.assertEqual(checked.api('run')['functions']['run']['result'],'Report')
                        continue
                    if case['id'] == 'two-simultaneous-owners-one-family':
                        record = json.loads((PACKET.parent / 'count-four/ADOPTION.json').read_text())
                        migration = record['additional_historical_adoptions'][0]
                        self.assertEqual(case, migration['original_case'])
                        checked = self.checked_files(case['files'], self.library())
                        self.assertTrue(count_nodes(checked))
                        self.assertTrue(checked.observation['resources'])
                        continue
                    if case['id'] in adopted:
                        self.assertEqual(case['intended_R1'], adopted[case['id']]['historical'])
                        self.assertEqual(adopted[case['id']]['R2_with_matching_provider'], {'status': 'checked'})
                        checked = self.checked_files(case['files'], self.library())
                        self.assertTrue(count_nodes(checked))
                        self.assertTrue(checked.observation['failure_scope_report']['public_admission'])
                        continue
                    if case['id'] in {
                        'acquire-inside-live-loop', 'acquire-inside-zero-loop', 'acquirer-in-owner-free-for-body',
                        'acquirer-in-while-condition', 'inner-for-endpoint-in-for', 'inner-for-endpoint-in-while',
                        'owner-builtin-bytes-mixture', 'owner-builtin-words-mixture',
                        'top-endpoint-with-live-owner', 'zero-trip-outer-still-checks-acquirer',
                    }:
                        self.checked_files(case['files'], self.library())
                        continue
                    local_errors = {'multiple-resource-families': 'S_LIBRARY', 'owner-host-mixture': 'S_TYPE',
                                    'public-owner-input': 'S_VISIBILITY', 'public-owner-result': 'S_VISIBILITY',
                                    'unused-import-in-owner-count-graph': 'S_VISIBILITY'}
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked_files(case['files'], self.library())
                    self.assertEqual(caught.exception.code, local_errors.get(case['id'], case['intended_R1']['code']))

    def test_M1_safe_unused_resource_requires_real_binding_and_preserves_APIs(self):
        provider = PACKET / 'migration/provider/owned/library.vive'
        checked = load(PACKET / 'migration/M1.vive', self.library('M1', provider))
        intended = json.loads((PACKET / 'migration/contract.json').read_text())['intended_R1']['API']
        self.assertTrue(count_nodes(checked))
        self.assertEqual(checked.api(), intended['full'])
        self.assertEqual(checked.api('run'), intended['selected_run'])
        with self.assertRaises(Diagnostic) as caught:
            load(PACKET / 'migration/M1.vive')
        self.assertEqual(caught.exception.code, 'S_LIBRARY')

    def test_R3_adopts_explicit_instances_without_rewriting_R1_contract(self):
        cases = json.loads((PACKET / 'representations/cases.json').read_text())['cases']
        paths = {
            'X1': PACKET / 'representations/providers/reader.vive',
            'X2': PACKET / 'representations/providers/reader-and-scalar.vive',
            'X3': ROOT / 'core/std/owned_vector.vive',
            'X4': ROOT / 'core/std/owned_deque.vive',
        }
        for case in cases:
            label = case['id'].split('-')[0]
            library = self.library(label, paths[label])
            with self.subTest(case=case['id']):
                # Every provider/while prerequisite was independently run before
                # this feature, including the otherwise eligible physical types.
                control = load(PACKET / 'representations' / case['control'], library)
                migrations = json.loads((ROOT / 'surface/tests/collections/counted/cases.json').read_text())['R3_migrations']['cases']
                adoption = next(c for c in migrations if c['id'] == case['id'])
                self.assertEqual(adoption['R3'], 'checked')
                self.assertEqual(adoption['from_R1'], 'checked' if case['intended_R1']['status'] == 'checked'
                                 else 'rejected ' + case['intended_R1']['code'])
                candidate = load(PACKET / 'representations' / case['candidate'], library)
                self.assertTrue(count_nodes(candidate))
                self.assertEqual(candidate.api(), control.api())

    def test_owner_composition_requires_its_provider_and_authored_finalizer(self):
        source = (PACKET / 'legacy/candidate.vive').read_text()
        with self.assertRaises(Diagnostic) as caught:
            project({'source.vive': source})
        self.assertEqual(caught.exception.code, 'S_LIBRARY')
        tree = parse(source)
        owner = next(d for d in tree['declarations'] if d['kind'] == 'resource')
        finalizer = owner['finalizer']['text']
        project({'source.vive': source}, self.library())
        with self.assertRaises(Diagnostic) as caught:
            project({'source.vive': source.replace('using ' + finalizer, 'using absent')}, self.library())
        self.assertEqual(caught.exception.code, 'S_RESOURCE')

    def test_scalar_forwarding_with_import_alias_core_survives_linking(self):
        files = {
            'dep.vive': 'module dep; pub domain N=0..3; pub value(n:N)->N {return n;}',
            'source.vive': ('module client; import dep as core; pub forwarded=core.value(); '
                            'pub run(n:core.N)->core.N {for i in 0..n {} return forwarded(n);}')}
        checked = self.checked_files(files, None)
        self.assertFalse(count_nodes(checked) and checked.observation['resources'])
        self.assertEqual(checked.api('run')['functions']['run']['result'], 'dep.N')

    def test_projection_requires_a_real_provider(self):
        source = ('module placeholder; domain N=0..3; domain Done=0..0; '
                  'resource X using close; close(take x:X)->Result[Done,Done]; '
                  'sum Read {Err,Ok(N)} core {missing}->Read; '
                  'pub run(n:N)->N {for i in 0..n {} return 0;}')
        with self.assertRaises(Diagnostic) as caught:
            self.checked_files({'source.vive': source}, None)
        self.assertEqual(caught.exception.code, 'S_LIBRARY')

    def test_loop_can_acquire_after_consumption_before_return(self):
        seed = (PACKET / 'acquirers/top-level/candidate.vive').read_text()
        prefix = seed[:seed.index('pub run(')]
        source = prefix + '''pub run(limit:Count,mode:Mode,value:Byte)->Total {
          match open_reader() {
            Err(_) => {return 0;}
            Ok(h) => {
              for i in 0..limit {
                final := close_reader(h);
                ignored := acquire_count();
                return 0;
              }
              final := close_reader(h);
              return 0;
            }
          }
        }'''
        self.checked_files({'source.vive': source}, self.library())


if __name__ == '__main__':
    unittest.main()
