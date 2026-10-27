"""Corrupted evidence must not pass because totals and pass flags still match."""
import copy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'scripts'))
from spec_evidence import (check_parameter_evidence, check_transition_evidence,
                           check_retained_evidence, check_owner_helper_evidence,
                           check_ticket_evidence, check_owner_loop_evidence, check_outcome_inference_evidence, check_three_cause_evidence, check_nested_evidence)


class ParameterEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.evidence = json.loads((ROOT/'docs/spec/results/surface-parameters.json').read_text())
        cls.cases = json.loads((ROOT/'surface/tests/parameters/cases.json').read_text())['cases']
        cls.owners = json.loads((ROOT/'surface/tests/resources/exit-policy.json').read_text())['cases']

    def check(self, evidence):
        check_parameter_evidence(evidence, self.cases, self.owners)

    def test_retained_record_and_semantically_irrelevant_row_order(self):
        self.check(self.evidence)
        changed = copy.deepcopy(self.evidence)
        changed['runs']['parameters-clang']['runs'].reverse()
        changed['runs']['parameters-owned-clang']['reference'].reverse()
        for rows in changed['runs']['parameters-owned-clang']['native'].values():
            rows.reverse()
        self.check(changed)

    def test_mislabeled_parameter_rows_preserve_totals_but_reject(self):
        for field, value in [('entry', 'missing'), ('strategy', 'other')]:
            with self.subTest(field=field):
                changed = copy.deepcopy(self.evidence)
                changed['runs']['parameters-clang']['runs'][0][field] = value
                with self.assertRaises(AssertionError): self.check(changed)
        for mode in ('duplicate', 'rebalance-counts'):
            with self.subTest(mode=mode):
                changed = copy.deepcopy(self.evidence)
                rows = changed['runs']['parameters-clang']['runs']
                if mode == 'duplicate':
                    rows[-1]['strategy'], rows[-1]['entry'] = rows[0]['strategy'], rows[0]['entry']
                else:
                    rows[0]['cases'] -= 1; rows[1]['cases'] += 1
                with self.assertRaises(AssertionError): self.check(changed)

    def test_owner_reference_ids_inputs_payloads_and_strategies(self):
        for mode in ('id', 'strategy', 'inputs', 'words', 'fault', 'duplicate'):
            with self.subTest(mode=mode):
                changed = copy.deepcopy(self.evidence)
                rows = changed['runs']['parameters-owned-gcc']['reference']
                if mode == 'id': rows[0]['id'] = 'missing'
                elif mode == 'strategy': rows[0]['strategy'] = 'other'
                elif mode == 'inputs': rows[0]['observed']['inputs'][1] += 1
                elif mode == 'words': rows[0]['observed']['words'][1] += 1
                elif mode == 'fault': rows[0]['observed']['fault'] = 'unexpected'
                else: rows[-1] = copy.deepcopy(rows[0])
                with self.assertRaises(AssertionError): self.check(changed)

    def test_native_labels_and_post_merge_records_are_checked(self):
        changed = copy.deepcopy(self.evidence)
        native = changed['runs']['parameters-owned-clang']['native']
        rows = native.pop('inline-O0'); native['inline-other'] = rows
        with self.assertRaises(AssertionError): self.check(changed)
        changed = copy.deepcopy(self.evidence)
        changed['post_merge_replay']['runs']['parameters-current-owned']['reference'][0]['observed']['ok'] = False
        with self.assertRaises(AssertionError): self.check(changed)


class TransitionEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.evidence = json.loads((ROOT/'docs/spec/results/surface-owner-outcomes.json').read_text())
        base = ROOT/'surface/tests/transitions/outcomes'
        cls.cases = json.loads((base/'cases.json').read_text())['cases']
        cls.rejections = json.loads((base/'rejections.json').read_text())['cases']

    def check(self, evidence):
        check_transition_evidence(evidence, self.cases, self.rejections)

    def test_retained_record_and_irrelevant_order(self):
        self.check(self.evidence)
        changed = copy.deepcopy(self.evidence)
        for run in changed['runs'].values():
            run['reference'].reverse()
            run['rejections'].reverse()
            for rows in run['native'].values(): rows.reverse()
        self.check(changed)

    def test_wrong_behavior_and_duplicate_reference_are_rejected(self):
        for mode in ('duplicate', 'status', 'payload', 'events'):
            with self.subTest(mode=mode):
                changed = copy.deepcopy(self.evidence)
                run = changed['runs']['gcc']
                if mode == 'duplicate': run['reference'][-1] = copy.deepcopy(run['reference'][0])
                elif mode == 'status': run['reference'][0]['observed']['ok'] = False
                elif mode == 'payload': run['native']['shared-O2'][0]['observed']['words'][1] += 1
                else: run['native']['inline-sanitized'][0]['observed']['events'].reverse()
                with self.assertRaises(AssertionError): self.check(changed)

    def test_rejections_and_later_variant_identity_are_checked(self):
        for mode in ('variant', 'source-refusal', 'grant', 'control'):
            with self.subTest(mode=mode):
                changed = copy.deepcopy(self.evidence)
                run = changed['runs']['clang']
                if mode == 'variant': changed['runs']['reversed']['source_variant'] = 'base'
                elif mode == 'source-refusal': run['rejections'][0]['diagnostic']['code'] = 'OTHER'
                elif mode == 'grant': run['rejections'][-1]['stdout_empty'] = False
                else: run['controls'][0]['observed']['words'][0] = 3
                with self.assertRaises(AssertionError): self.check(changed)


class RetainedEvidence(unittest.TestCase):
    def test_retained_trap_and_case_identity_cannot_be_relabelled(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-retained-owner.json').read_text())
        base=ROOT/'surface/tests/transitions'
        cases=json.loads((base/'outcomes/cases.json').read_text())['cases']
        cases+=json.loads((base/'retained/cases.json').read_text())['additional_cases']
        refusals=json.loads((base/'retained/rejections.json').read_text())['cases']
        guards=json.loads((base/'retained/guard-cases.json').read_text())['cases']
        check_retained_evidence(evidence,cases,refusals,guards)
        for mode in ('client','missing-retained-case','lost-abort','returned-instead-of-trap'):
            with self.subTest(mode=mode):
                changed=copy.deepcopy(evidence);run=changed['runs']['clang']
                if mode=='client':run['client']='returned'
                elif mode=='missing-retained-case':run['reference'].pop()
                elif mode=='lost-abort':run['native']['shared-O2'][-4]['observed']['events'].pop()
                else:run['native']['inline-sanitized'][-4]['observed']['status']='returned'
                with self.assertRaises(AssertionError):check_retained_evidence(changed,cases,refusals,guards)


class OwnerHelperEvidence(unittest.TestCase):
    def test_helper_identity_custody_and_trap_evidence_cannot_be_relabelled(self):
        evidence = json.loads((ROOT/'docs/spec/results/surface-owner-helpers.json').read_text())
        base = ROOT/'surface/tests/resources'
        cases = json.loads((base/'exit-policy.json').read_text())['cases']
        refusals = json.loads((base/'helpers/rejections.json').read_text())['cases']
        check_owner_helper_evidence(evidence, cases, refusals)
        for mode in ('wrong-input', 'missing-case', 'lost-close', 'duplicate-refusal',
                     'unrun-later', 'undetected-trap', 'post-merge-variant'):
            with self.subTest(mode=mode):
                changed = copy.deepcopy(evidence)
                run = changed['runs']['owner-helpers-clang']
                if mode == 'wrong-input': run['reference'][0]['observed']['inputs'][0] += 1
                elif mode == 'missing-case': run['reference'].pop()
                elif mode == 'lost-close': run['native']['shared-O2'][0]['observed']['finalizations'] = 0
                elif mode == 'duplicate-refusal':
                    row = next(r for r in run['rejections']
                               if isinstance(r, dict) and r['id'] == refusals[0]['id'])
                    run['rejections'].append(copy.deepcopy(row))
                elif mode == 'unrun-later':
                    changed['runs']['owner-helper-later-gcc']['postimplementation_variant'] = False
                elif mode == 'undetected-trap':
                    changed['runs']['owner-helper-controls-clang']['swallowed_trap_admitted'] = False
                else:
                    if 'post_merge_replay' not in changed:
                        changed['post_merge_replay'] = {'runs': {
                            phase+'-'+cc: copy.deepcopy(changed['runs'][prefix+cc])
                            for phase, prefix in [('base', 'owner-helpers-'), ('later', 'owner-helper-later-')]
                            for cc in ('clang', 'gcc')}}
                    changed['post_merge_replay']['runs']['later-gcc']['source_variant'] = 'base'
                with self.assertRaises(AssertionError):
                    check_owner_helper_evidence(changed, cases, refusals)


class TicketEvidence(unittest.TestCase):
    def test_external_state_is_not_replaced_by_custody_or_success_flags(self):
        evidence = json.loads((ROOT/'docs/spec/results/surface-commit-ticket.json').read_text())
        base = ROOT/'surface/tests/resources/commit-ticket'
        cases = json.loads((base/'cases.json').read_text())['cases']
        refusals = json.loads((base/'rejections.json').read_text())['cases']
        check_ticket_evidence(evidence, cases, refusals)
        for mode in ('lost-external-effect', 'wrong-cleanup', 'duplicate-row',
                     'missing-uncertainty', 'fake-control', 'wrong-input'):
            with self.subTest(mode=mode):
                changed = copy.deepcopy(evidence)
                run = changed['runs']['gcc']
                row = next(r for r in run['native']['shared-O2']
                           if r['id'] == 'unknown-already-committed')
                if mode == 'lost-external-effect': row['observed']['committed'] = False
                elif mode == 'wrong-cleanup': row['observed']['aborts'] = 1
                elif mode == 'duplicate-row':
                    run['reference'][-1] = copy.deepcopy(run['reference'][0])
                elif mode == 'missing-uncertainty': row['observed']['variant'] = 'Confirmed'
                elif mode == 'fake-control': run['controls'][-1]['observed']['committed'] = True
                else: run['reference'][0]['observed']['inputs'][0] = 1
                with self.assertRaises(AssertionError):
                    check_ticket_evidence(changed, cases, refusals)


class OwnerLoopEvidence(unittest.TestCase):
    def test_loop_exits_entries_and_custody_remain_independent_observations(self):
        evidence = json.loads((ROOT/'docs/spec/results/surface-owner-loops.json').read_text())
        base = ROOT/'surface/tests/resources/loops'
        cases = json.loads((base/'cases.json').read_text())['cases']
        refusals = json.loads((base/'rejections.json').read_text())['cases']
        owners = json.loads((base.parent/'exit-policy.json').read_text())['cases']
        check_owner_loop_evidence(evidence, cases, refusals, owners)
        for mode in ('wrong-entry', 'wrong-break', 'lost-zero-cleanup', 'published-trap', 'lost-promotion',
                     'changed-replay-tree', 'dirty-replay', 'wrong-replay-commit', 'wrong-replay-result',
                     'executed-dirty-source'):
            with self.subTest(mode=mode):
                changed = copy.deepcopy(evidence); run = changed['runs']['clang']
                zero = next(r for r in run['native']['shared-early-O2']
                            if r['id'] == 'zero-exit-retains-trap-cleanup')
                if mode == 'wrong-entry': run['reference'][0]['entry'] = 'early'
                elif mode == 'wrong-break':
                    row = next(r for r in run['native']['inline-run-O0'] if r['id'] == 'break-preserves-reader')
                    row['observed']['value'] = 5
                elif mode == 'lost-zero-cleanup': zero['observed']['finalizations'] = 0
                elif mode == 'published-trap': zero['observed']['output_unchanged'] = False
                elif mode == 'lost-promotion': changed['older_helper_replay']['gcc']['promoted_sources'] = []
                else:
                    replay = changed['committed_source_replay']; run = replay['runs']['gcc']
                    if mode == 'changed-replay-tree': run['source_state_end']['tree'] = '0' * 40
                    elif mode == 'dirty-replay': run['source_state_start']['tracked_clean'] = False
                    elif mode == 'wrong-replay-commit': run['git_base'] = '0' * 40
                    elif mode == 'wrong-replay-result': run['reference'][0]['observed']['words'][1] = 99
                    else: replay['dirty_source_control']['reference'] = [run['reference'][0]]
                with self.assertRaises(AssertionError):
                    check_owner_loop_evidence(changed, cases, refusals, owners)


class OutcomeInferenceEvidence(unittest.TestCase):
    def test_outcomes_order_and_refusals_match_the_frozen_contracts(self):
        evidence = json.loads((ROOT/'docs/spec/results/surface-outcome-inference.json').read_text())
        cases = json.loads((ROOT/'surface/tests/parameters/cases.json').read_text())['cases']
        additions = json.loads((ROOT/'surface/tests/inference/outcomes/cases.json').read_text())
        historical = json.loads((ROOT/'surface/tests/parameters/rejections.json').read_text())['cases']
        check_outcome_inference_evidence(evidence,cases,additions,historical)
        for change in ('wrong-result','wrong-input','duplicate-group','missing-refusal','lost-promotion','fake-control'):
            with self.subTest(change=change):
                edited=copy.deepcopy(evidence);run=edited['optimized_replay']['runs']['gcc']
                if change=='wrong-result': run['observations'][0]['native']['O2'][0]['words'][0]=99
                elif change=='wrong-input': run['observations'][0]['inputs'][0][0]=99
                elif change=='duplicate-group': run['observations'][-1]=copy.deepcopy(run['observations'][0])
                elif change=='missing-refusal': run['rejections'].pop()
                elif change=='lost-promotion': run['promoted_sources']=[]
                else: run['controls'][-1]['observed']['words']=[2,3,0]
                with self.assertRaises(AssertionError):
                    check_outcome_inference_evidence(edited,cases,additions,historical)


class ThreeCauseEvidence(unittest.TestCase):
    def test_exact_values_guards_refusals_and_promoted_source(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-three-causes.json').read_text())
        corpus=json.loads((ROOT/'surface/tests/structured/three-causes/cases.json').read_text())
        check_three_cause_evidence(evidence,corpus)
        for cohort in ('original','post-merge'):
            for change in ('lost-third-cause','wrong-input','duplicate','missing-profile',
                           'owned-refusal','promotion','guard-control','standalone'):
                with self.subTest(change=change):
                    edited=copy.deepcopy(evidence);run=(edited['records'] if cohort=='original' else edited['post_merge_replay']['records'])['gcc']
                    if change=='lost-third-cause':run['observations'][0]['native']['O2'][7]['words'][3]=0
                    elif change=='wrong-input':run['observations'][0]['reference'][0]['inputs'][0]=1
                    elif change=='duplicate':run['observations'][-1]=copy.deepcopy(run['observations'][0])
                    elif change=='missing-profile':run['observations'][0]['native'].pop('sanitized')
                    elif change=='owned-refusal':run['rejections']=[r for r in run['rejections'] if r['id']!='wide-owned-outcome']
                    elif change=='promotion':run['promoted_sources']=[]
                    elif change=='guard-control':run['controls'][1]['native'][0]['ok']=False
                    else:run['standalone'][-1]['observed']={'status':'ok','value':4}
                    with self.assertRaises(AssertionError):check_three_cause_evidence(edited,corpus)


class NestedOwnerEvidence(unittest.TestCase):
    def test_identity_order_causes_and_provenance_are_not_just_totals(self):
        evidence=json.loads((ROOT/'docs/spec/results/surface-nested-owners.json').read_text())
        base=ROOT/'surface/tests/resources'
        load=lambda p:json.loads((base/p).read_text())['cases']
        args=[load('nested/cases.json'),load('nested/join-cases.json'),load('nested/rejections.json'),
              dict(helpers=load('exit-policy.json'),loops=load('loops/cases.json'),ticket=load('commit-ticket/cases.json'))]
        check_nested_evidence(evidence,*args)
        for cohort in ('base','joins'):
            for mode in ('wrong-identity','wrong-order','missing-close','leak','duplicate',
                         'missing-profile','dirty-source','changed-tree','fake-control','lost-refusal',
                         'lost-trust','promoted-failure','old-loop','old-ticket','lost-pair'):
                with self.subTest(cohort=cohort,mode=mode):
                    changed=copy.deepcopy(evidence);run=changed['runs'][cohort]['gcc']
                    row=run['native']['shared-O2'][0]['observed']
                    if mode=='wrong-identity': row['events'][2]='read:inner:ok:5'
                    elif mode=='wrong-order': row['events'][-2:]=list(reversed(row['events'][-2:]))
                    elif mode=='missing-close':row['finalizations'][0]=0
                    elif mode=='leak':row['live'][0]=True
                    elif mode=='duplicate':run['reference'][-1]=copy.deepcopy(run['reference'][0])
                    elif mode=='missing-profile':run['native'].pop('inline-sanitized')
                    elif mode=='dirty-source':run['source_state_start']['tracked_clean']=False
                    elif mode=='changed-tree':run['source_state_end']['tree']='0'*40
                    elif mode=='fake-control':run['controls'][0]['native']['words'][1]=5
                    elif mode=='lost-refusal':run['rejections'].pop()
                    elif mode=='lost-trust':run['grants'].pop()
                    elif mode=='promoted-failure':changed['initial_incomplete_runs']['gcc']['status']='passed'
                    elif mode=='old-loop':changed['older_corpus_replay']['loops']['native']['shared-run-O2'][0]['observed']['finalizations']=0
                    elif mode=='old-ticket':changed['older_corpus_replay']['ticket']['native']['shared-O2'][0]['observed']['committed']=False
                    else:next(n for n in changed['paired_query']['observed']['nominals'] if n['name']=='PairPos')['pairedRoots']=[]
                    with self.assertRaises(AssertionError):check_nested_evidence(changed,*args)


if __name__ == '__main__': unittest.main()
