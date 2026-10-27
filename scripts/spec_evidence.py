"""Join retained Surface evidence to independent cases; never execute a compiler."""
from collections import Counter

STRATEGIES = ('inline', 'shared')
PROFILES = ('O0', 'O2', 'sanitized')
FLOWS = {'early-ok': 0, 'early-err': 1, 'guard-before-open': 2,
         'guard-after-open': 3, 'read-then-guard': 4}
TAGS = {'Ok': 0, 'Operation': 1, 'Cleanup': 2, 'Both': 3, 'Open': 4}


def indexed(records, key, expected_keys):
    rows = {key(record): record for record in records}
    assert len(rows) == len(records), 'duplicate evidence row'
    assert set(rows) == set(expected_keys), 'missing, unexpected or mislabeled evidence row'
    return rows


def check_parameter_run(run, cases):
    assert run['passed'] and run['status'] == 'passed'
    assert run['case_count'] == len(cases)
    counts = Counter(case['entry'] for case in cases)
    expected = {(strategy, entry) for strategy in STRATEGIES for entry in counts}
    rows = indexed(run['runs'], lambda row: (row['strategy'], row['entry']), expected)
    for (strategy, entry), row in rows.items():
        assert row['cases'] == counts[entry], f'{strategy}/{entry}: case count differs from oracle'
        assert row['reference'] == 'passed'
        assert row['native'] == dict.fromkeys(PROFILES, 'passed')
    assert len(run['rejections']) == 9 and len(run['controls']) == 2
    assert all(control['admitted'] and control['detected'] for control in run['controls'])


def owner_reference(case):
    # Encode literal frozen expectations, without simulating resource cleanup.
    expected = case['expected']
    words = []
    if expected['status'] == 'returned':
        variant = expected['variant']
        if variant == 'Both':
            words = [TAGS[variant], expected['primary'], expected['secondary']]
        else:
            words = [TAGS[variant], expected['value'] if variant == 'Ok' else expected['error'], 0]
    return {'inputs': [FLOWS[case['flow']], case['value']],
            'ok': expected['status'] == 'returned', 'words': words, 'fault': None}


def check_owned_run(run, cases):
    assert run['passed'] and run['status'] == 'passed'
    assert run['case_count'] == len(cases)
    expected = {(strategy, case['id']) for strategy in STRATEGIES for case in cases}
    rows = indexed(run['reference'], lambda row: (row['strategy'], row['id']), expected)
    for strategy in STRATEGIES:
        for case in cases:
            assert rows[(strategy, case['id'])]['observed'] == owner_reference(case), 'owner Reference behavior differs'
    assert set(run['native']) == {strategy + '-' + profile for strategy in STRATEGIES for profile in PROFILES}
    for observations in run['native'].values():
        rows = indexed(observations, lambda row: row['id'], [case['id'] for case in cases])
        for case in cases:
            assert rows[case['id']]['observed'] == case['expected'], 'owner native behavior differs'


def check_parameter_evidence(evidence, cases, owner_cases):
    assert evidence['status'] == 'passed' and evidence['generated_from_surface']
    assert evidence['case_count'] == len(cases)
    for compiler in ('clang', 'gcc'):
        check_parameter_run(evidence['runs']['parameters-' + compiler], cases)
        check_owned_run(evidence['runs']['parameters-owned-' + compiler], owner_cases)
    if 'post_merge_replay' in evidence:
        runs = evidence['post_merge_replay']['runs']
        check_parameter_run(runs['parameters-current-clang'], cases)
        check_owned_run(runs['parameters-current-owned'], owner_cases)


TRANSITION_HOLDOUTS = {'ordinary-success', 'close-error-zero', 'close-error-upper-bound',
                      'zero-close-and-release-errors', 'trap-after-zero-close-error',
                      'returned-cause-guard-needs-held-finalizer', 'trap-before-close'}


def check_transition_run(run, cases, rejections, variant='base'):
    assert run['passed'] and run['status'] == 'passed' and run['generated_from_surface']
    assert run.get('source_variant', 'base') == variant
    selected = [c for c in cases if c['id'] in TRANSITION_HOLDOUTS] if variant in ('reversed', 'scalar-first') else cases
    assert run['case_count'] == len(selected)
    expected = {(strategy, case['id']) for strategy in STRATEGIES for case in selected}
    rows = indexed(run['reference'], lambda row: (row['strategy'], row['id']), expected)
    for strategy in STRATEGIES:
        for case in selected:
            wanted = dict(inputs=case['inputs'], ok=case['expected']['status'] == 'returned',
                          words=case['expected']['words'], fault=None)
            assert rows[(strategy, case['id'])]['observed'] == wanted, 'transition Reference behavior differs'
    assert set(run['native']) == {s + '-' + p for s in STRATEGIES for p in PROFILES}
    for observations in run['native'].values():
        rows = indexed(observations, lambda row: row['id'], [c['id'] for c in selected])
        for case in selected:
            assert rows[case['id']]['observed'] == case['expected'], 'transition native behavior differs'
    grants = {s + suffix for s in STRATEGIES for suffix in ('-ungranted', '-wrong-grant')}
    refused = {r['id']: r['diagnostic'] for r in rejections} if variant == 'base' else {}
    rows = indexed(run['rejections'], lambda row: row['id'], grants | set(refused))
    for label in grants:
        assert rows[label]['stdout_empty']
    for label, diagnostic in refused.items():
        assert rows[label]['diagnostic']['code'] == diagnostic
    controls = indexed(run['controls'], lambda row: row['id'], ['discard-zero-close-cause'])
    control = controls['discard-zero-close-cause']
    assert control['admitted'] and control['detected']
    original = next(c['expected'] for c in cases if c['id'] == 'zero-close-and-release-errors')
    assert control['observed'] == {**original, 'words': [2, 1, 0]}


def check_transition_evidence(evidence, cases, rejections):
    assert evidence['status'] == 'passed' and evidence['generated_from_surface']
    assert evidence['case_count'] == len(cases)
    assert evidence['reference_per_compiler'] == len(cases) * len(STRATEGIES)
    assert evidence['native_per_compiler'] == len(cases) * len(STRATEGIES) * len(PROFILES)
    assert set(evidence['runs']) == {'clang', 'gcc', 'reversed', 'scalar-first'}
    for label, run in evidence['runs'].items():
        check_transition_run(run, cases, rejections, label if label in ('reversed', 'scalar-first') else 'base')
    if 'post_merge_replay' in evidence:
        runs = evidence['post_merge_replay']['runs']
        assert set(runs) == {'clang', 'gcc'}
        for run in runs.values():
            check_transition_run(run, cases, rejections)


def check_retained_evidence(evidence, cases, rejections, guard_cases=None):
    assert evidence['status'] == 'passed' and evidence['generated_from_surface']
    assert evidence['case_count'] == len(cases)
    assert evidence['reference_per_compiler'] == len(cases) * len(STRATEGIES)
    assert evidence['native_per_compiler'] == len(cases) * len(STRATEGIES) * len(PROFILES)
    assert set(evidence['runs']) == {'clang', 'gcc'}
    for run in evidence['runs'].values():
        assert run['client'] == 'retained'
        check_transition_run(run, cases, rejections)
    if 'post_merge_replay' in evidence:
        runs = evidence['post_merge_replay']['runs']
        assert set(runs) == {'clang', 'gcc'}
        for run in runs.values():
            assert run['client'] == 'retained'
            check_transition_run(run, cases, rejections)
    if 'later_guard_holdouts' in evidence:
        assert guard_cases is not None
        runs = evidence['later_guard_holdouts']['runs']
        assert set(runs) == {'clang', 'gcc'}
        for run in runs.values():
            assert run['client'] == 'retained' and run['postimplementation_variant']
            check_transition_run(run, guard_cases, [], 'retained-guard')


def check_owner_helper_evidence(evidence, cases, rejections):
    assert evidence['status'] == 'passed' and evidence['generated_from_surface']
    assert evidence['case_count'] == len(cases)
    assert evidence['reference_per_compiler_per_source'] == len(cases)*2
    assert evidence['native_per_compiler_per_source'] == len(cases)*6
    def check_run(run, later):
        variant = ('later-private-owner-helper-propagation' if later
                   else 'private-retained-owner-helpers')
        assert run['source_variant'] == variant
        check_owned_run(run, cases)
        if later:
            assert run['postimplementation_variant']
        else:
            rows = [r for r in run['rejections'] if isinstance(r, dict)]
            expected = {case['id']: case['diagnostic'] for case in rejections}
            selected = indexed([r for r in rows if r['id'] in expected],
                               lambda row: row['id'], expected)
            for name, row in selected.items():
                assert row['diagnostic']['code'] == expected[name]

    def check_control(control):
        assert control['status'] == 'passed'
        assert control['lost_owner_rejected'] and control['swallowed_trap_admitted']
        original = next(c['expected'] for c in cases if c['id'] == control['detected_against_case'])
        observed = control['observed']
        assert observed != original and observed['status'] == 'returned'
        assert observed['finalizations'] == 1 and observed['live'] == 0
        assert observed['events'] == original['events']

    for compiler in ('clang', 'gcc'):
        for prefix in ('owner-helpers-', 'owner-helper-later-'):
            run = evidence['runs'][prefix+compiler]
            check_run(run, prefix == 'owner-helper-later-')
        check_control(evidence['runs']['owner-helper-controls-'+compiler])
    if 'post_merge_replay' in evidence:
        runs = evidence['post_merge_replay']['runs']
        assert set(runs) == {'base-clang', 'base-gcc', 'later-clang', 'later-gcc'}
        for name, run in runs.items():
            check_run(run, name.startswith('later-'))
        assert set(evidence['post_merge_controls']) == {'clang', 'gcc'}
        for control in evidence['post_merge_controls'].values():
            check_control(control)


def check_ticket_evidence(evidence, cases, refusals):
    """Custody does not substitute for the independently observed external state."""
    assert evidence['status'] == 'passed' and evidence['generated_from_surface']
    assert evidence['case_count'] == len(cases)
    tags = {'Confirmed': 0, 'Unknown': 1, 'Cleanup': 2, 'Both': 3, 'Open': 4}
    expected = {}
    for case in cases:
        outcome = case['expected']
        words = []
        if outcome['status'] == 'returned':
            tag = tags[outcome['variant']]
            words = [tag, outcome['primary'] if tag == 3 else
                     outcome['error'] if tag else outcome['value'],
                     outcome['secondary'] if tag == 3 else 0]
        expected[case['id']] = dict(inputs=case['inputs'],
            ok=outcome['status'] == 'returned', words=words, fault=None)
    def check_run(run):
        assert run['status'] == 'passed' and run['passed']
        assert run['case_count'] == len(cases)
        rows = indexed(run['reference'], lambda r: (r['strategy'], r['id']),
                       {(s, c['id']) for s in STRATEGIES for c in cases})
        for (_, name), row in rows.items():
            assert row['observed'] == expected[name]
        assert set(run['native']) == {s+'-'+p for s in STRATEGIES for p in PROFILES}
        for profile in run['native'].values():
            rows = indexed(profile, lambda r: r['id'], expected)
            for case in cases:
                assert rows[case['id']]['observed'] == case['expected']
        denied = indexed(run['rejections'], lambda r: r['id'],
                         {c['id'] for c in refusals} |
                         {s+'-'+grant for s in STRATEGIES for grant in ('ungranted','wrong-grant')})
        for case in refusals:
            assert denied[case['id']]['diagnostic']['code'] == case['diagnostic']
        for s in STRATEGIES:
            for grant in ('ungranted','wrong-grant'):
                assert denied[s+'-'+grant]['stdout_empty']
        controls = indexed(run['controls'], lambda r: r['id'],
                           {'discard-unknown-zero','release-resets-external-state'})
        original = next(c['expected'] for c in cases if c['id'] == 'unknown-already-committed')
        for name, control in controls.items():
            assert control['admitted'] and control['detected']
            observed = control['observed']
            assert observed != original
            assert observed['events'] == original['events']
            assert observed['releases'] == 1 and observed['live'] == 0
            if name == 'discard-unknown-zero':
                assert observed['variant'] == 'Confirmed' and observed['committed']
            else:
                assert not observed['committed']
                assert {k:v for k,v in observed.items() if k != 'committed'} == {
                    k:v for k,v in original.items() if k != 'committed'}
    assert set(evidence['runs']) == {'clang', 'gcc'}
    for run in evidence['runs'].values(): check_run(run)
    if 'post_merge_replay' in evidence:
        runs = evidence['post_merge_replay']['runs']
        assert set(runs) == {'clang', 'gcc'}
        for run in runs.values(): check_run(run)


def check_owner_loop_evidence(evidence, cases, refusals, owner_cases):
    assert evidence['status'] == 'passed' and evidence['generated_from_surface']
    assert evidence['case_count'] == len(cases)
    tags = {'Ok': 0, 'Read': 1, 'Cleanup': 2, 'Both': 3, 'Open': 4}
    entries = {c['entry'] for c in cases}
    expected = {}
    for case in cases:
        result = case['expected']; words = []
        if result['status'] == 'returned':
            tag = tags[result['variant']]
            words = [tag, result['primary'] if tag == 3 else
                     result['error'] if tag else result['value'],
                     result['secondary'] if tag == 3 else 0]
        expected[case['id']] = dict(inputs=case['inputs'],
            ok=result['status'] == 'returned', words=words, fault=None)
    assert set(evidence['runs']) == set(evidence['older_helper_replay']) == {'clang','gcc'}
    def check_run(run):
        assert run['status'] == 'passed' and run['passed']
        assert run['case_count'] == len(cases)
        rows = indexed(run['reference'], lambda r: (r['strategy'],r['id']),
                       {(s,c['id']) for s in STRATEGIES for c in cases})
        for s in STRATEGIES:
            for case in cases:
                row = rows[s,case['id']]
                assert row['entry'] == case['entry'] and row['observed'] == expected[case['id']]
        assert set(run['native']) == {s+'-'+e+'-'+p for s in STRATEGIES for e in entries for p in PROFILES}
        for s in STRATEGIES:
            for entry in entries:
                selected = [c for c in cases if c['entry'] == entry]
                for profile in PROFILES:
                    rows = indexed(run['native'][s+'-'+entry+'-'+profile], lambda r:r['id'], [c['id'] for c in selected])
                    for case in selected: assert rows[case['id']]['observed'] == case['expected']
        grant_ids = {s+'-'+e+'-'+g for s in STRATEGIES for e in entries for g in ('ungranted','wrong-grant')}
        denied = indexed(run['rejections'],lambda r:r['id'],grant_ids | {c['id'] for c in refusals})
        for case in refusals: assert denied[case['id']]['diagnostic']['code'] == case['diagnostic']
        for name in grant_ids: assert denied[name]['stdout_empty']
        controls = indexed(run['controls'],lambda r:r['id'],{'include-value-after-break'})
        control = controls['include-value-after-break']; observed = control['observed']
        original = next(c['expected'] for c in cases if c['id']=='break-preserves-reader')
        assert control['admitted'] and control['detected'] and observed != original
        assert observed['value'] == 5 and observed['events'] == original['events']
        assert observed['finalizations'] == 1 and observed['live'] == 0
    for run in evidence['runs'].values(): check_run(run)
    for prior in evidence['older_helper_replay'].values():
        check_owned_run(prior,owner_cases)
        assert prior['promoted_sources'] == [dict(id='owner-loop',previous='S_RESOURCE',
            current='Core-admitted',strategies=['inline','shared'],behavior_corpus='surface/tests/resources/loops/')]
    replay = evidence['committed_source_replay']
    assert set(replay['runs']) == {'clang', 'gcc'}
    for run in replay['runs'].values():
        check_run(run)
        start, end = run['source_state_start'], run['source_state_end']
        assert run['require_clean_source'] is True
        assert start == end and start['tracked_clean'] is True
        assert start['commit'] == run['git_base'] == replay['source_commit']
        assert start['tree'] == replay['source_tree']
    dirty = replay['dirty_source_control']
    assert dirty['status'] == 'failed' and dirty['passed'] is False
    assert dirty['require_clean_source'] is True
    assert dirty['source_state_start']['tracked_clean'] is False
    assert dirty['error'] == 'committed replay requires clean tracked source'
    assert dirty['reference'] == [] and dirty['native'] == {}


def check_outcome_inference_evidence(evidence, cases, additions, historical):
    assert evidence['status'] == 'passed' and evidence['generated_from_surface']
    expected = {}
    def observation(case):
        result = case['expected']
        return dict(inputs=case['inputs'],ok=result['status']=='returned',words=result.get('words',[]),fault=None)
    entries = {case['entry'] for case in cases}
    for strategy in STRATEGIES:
        for entry in entries:
            selected = [c for c in cases if c['entry']==entry]
            expected['parameters',strategy,entry] = list(map(observation,selected))
        for case in additions['accepted']:
            for order in ('original','reversed'):
                expected[case['id']+'-'+order,strategy,case['entry']] = [observation(case)]
    denied = {c['id']:c['diagnostic'] for c in additions['rejected']}
    denied.update({'historical-'+c['id']:c['diagnostic'] for c in historical
                   if c['id']!='unresolved-private-outcome'})
    for cohort in (evidence['runs'], evidence['optimized_replay']['runs']):
        assert set(cohort) == {'clang','gcc'}
        for run in cohort.values():
            assert run['status']=='passed' and run['passed']
            rows = indexed(run['observations'],lambda r:(r['group'],r['strategy'],r['entry']),expected)
            for key, observations in expected.items():
                row = rows[key]
                assert row['inputs'] == [r['inputs'] for r in observations]
                assert row['reference'] == observations
                assert set(row['native']) == set(PROFILES)
                assert all(actual==observations for actual in row['native'].values())
            assert run['reference_count'] == sum(map(len,expected.values()))
            assert run['native_count'] == len(PROFILES)*run['reference_count']
            indexed(run['explicit_core_equal'],lambda r:(r['strategy'],r['entry']),
                    {(s,e) for s in STRATEGIES for e in entries})
            refusals = indexed(run['rejections'],lambda r:r['id'],denied)
            for name,code in denied.items(): assert refusals[name]['diagnostic']['code']==code
            assert run['promoted_sources']==[dict(id='unresolved-private-outcome',previous='S_TYPE',
                current='Core-admitted',strategies=['inline','shared'])]
            controls = indexed(run['controls'],lambda r:r['id'],{'swap-outcome-arguments','alias-private-parameter'})
            for control in controls.values():
                assert control['admitted'] and control['detected'] and control['observed']['ok']
            assert controls['swap-outcome-arguments']['observed']['inputs']==[3,1,2]
            assert controls['swap-outcome-arguments']['observed']['words']==[3,2,1]
            assert controls['alias-private-parameter']['observed']['inputs']==[0,1]
            assert controls['alias-private-parameter']['observed']['words']!=[2,3,0]


def check_three_cause_evidence(evidence, corpus):
    assert evidence['status'] == 'passed'
    assert set(evidence['records']) == {'clang', 'gcc'}
    def observation(case):
        result = case['expected']
        return dict(inputs=case['inputs'], ok=result['status']=='returned',
                    words=result.get('words', []), fault=None)
    expected = {}
    for strategy in STRATEGIES:
        for entry in corpus['dimensions']:
            expected['original',strategy,entry] = [observation(c) for c in corpus['cases'] if c['entry']==entry]
        expected['reversed',strategy,'copied'] = expected['original',strategy,'copied']
    denied = {c['id']:c['diagnostic'] for c in corpus['rejected']}
    cohorts=(evidence['records'],evidence['post_merge_replay']['records'])
    for cohort in cohorts:
        assert set(cohort)=={'clang','gcc'}
        for run in cohort.values():
            assert run['status']=='passed' and run['passed']
            assert run['source_freeze_commit']=='1cb2deb'
            rows = indexed(run['observations'],lambda r:(r['order'],r['strategy'],r['entry']),expected)
            for key, observations in expected.items():
                row = rows[key]
                assert row['reference']==observations
                assert set(row['native'])==set(PROFILES)
                assert all(values==observations for values in row['native'].values())
            assert run['reference_count']==sum(map(len,expected.values()))
            assert run['native_count']==len(PROFILES)*run['reference_count']
            refused=indexed(run['rejections'],lambda r:r['id'],denied)
            for name,code in denied.items():assert refused[name]['diagnostic']['code']==code
            assert run['promoted_sources']==[dict(id='three-field-declaration',previous='S_UNSUPPORTED',
                current='Core-admitted',strategies=['inline','shared'])]
            controls=indexed(run['controls'],lambda r:r['id'],{'swap-second-third-causes','drop-third-payload-guards'})
            for name,inputs,words in [('swap-second-third-causes',[1,2,3],[7,1,3,2]),
                                      ('drop-third-payload-guards',[4],[7,0,1,4])]:
                control=controls[name]
                assert control['admitted'] and control['detected']
                assert control['reference']==control['native']==[dict(inputs=inputs,ok=True,words=words,fault=None)]
            assert run['standalone']==[
                dict(inputs=[1,2,3],observed=dict(status='ok',value=3)),
                dict(inputs=[1,2,4],observed=dict(status='trap'))]
    for run in evidence['post_merge_replay']['records'].values():
        assert run['core_tools_built_from']==evidence['post_merge_replay']['core_tools_built_from']


def check_nested_run(run, cases, refusals, freeze):
    assert run['status'] == 'passed' and run['passed'] is True
    assert run['freeze_commit'] == freeze and run['case_count'] == len(cases)
    assert run['generated_from_surface'] is True
    assert run['require_clean_source'] is True
    start, end = run['source_state_start'], run['source_state_end']
    assert start == end and start['tracked_clean'] is True
    assert start['commit'] == run['git_base']
    for key in ('commit', 'tree'):
        assert len(start[key]) == 40 and int(start[key], 16) > 0
    assert len(run['core_tools_built_from']) == 40
    expected = []
    for strategy in ('inline', 'shared'):
        for case in cases:
            value = case['expected']
            expected.append(dict(strategy=strategy, id=case['id'], observed=dict(
                inputs=case['inputs'], ok=value['status'] == 'returned',
                words=value['words'], fault=None)))
    assert run['reference'] == expected
    assert set(run['native']) == {s+'-'+p for s in ('inline','shared')
                                 for p in ('O0','O2','sanitized')}
    expected = [dict(id=c['id'], observed=c['expected']) for c in cases]
    assert all(rows == expected for rows in run['native'].values())
    assert len(run['rejections']) == len(refusals)
    assert [r['id'] for r in run['rejections']] == [r['id'] for r in refusals]
    for row, case in zip(run['rejections'], refusals):
        assert row['diagnostic']['code'] == case['diagnostic']
    assert 'innermost' in run['rejections'][0]['diagnostic']['message']
    assert run['grants'] == [dict(id=s+g, stdout_empty=True)
        for s in ('inline','shared') for g in ('-ungranted','-wrong-grant')]
    assert len(run['controls']) == 1
    control = run['controls'][0]
    assert control['id'] == 'read-other-live-owner'
    assert control['admitted'] is True and control['detected'] is True
    assert control['reference'] == dict(inputs=[0,2], ok=True, words=[0,9,0,0], fault=None)
    assert control['native'] == dict(status='returned', words=[0,9,0,0],
        events=['open:outer:ok','open:inner:ok','read:inner:ok:9',
                'close:inner:ok:0','close:outer:ok:0'],
        finalizations=[1,1], live=[False,False])


def check_nested_evidence(evidence, base_cases, join_cases, refusals, older_cases):
    assert evidence['status'] == 'passed'
    assert set(evidence['runs']) == {'base', 'joins'}
    for name, cases, freeze in [('base',base_cases,'c546abb'),
                                ('joins',join_cases,'e085eac')]:
        assert set(evidence['runs'][name]) == {'clang','gcc'}
        for run in evidence['runs'][name].values():
            check_nested_run(run, cases, refusals, freeze)
            assert run['core_tools_built_from'] == evidence['core_tools_built_from']
            if name == 'joins': assert run['source_variant'] == 'later-branch-join-holdouts'
    # A harness failure after successful observations remains an incomplete run.
    assert len(evidence['initial_incomplete_runs']) == 2
    for run in evidence['initial_incomplete_runs'].values():
        assert run['status'] == 'failed' and run['passed'] is False
        assert len(run['reference']) == 84
        assert sum(map(len, run['native'].values())) == 252
        assert 'wrong-owner-model-check' in run['error'] and 'cannot load' in run['error']
        assert run['controls'] == []
    carry = evidence['older_corpus_replay']
    assert set(carry) == {'helpers', 'loops', 'ticket'}
    check_owned_run(carry['helpers'], older_cases['helpers'])
    for name, tags in [('loops', {'Ok':0,'Read':1,'Cleanup':2,'Both':3,'Open':4}),
                       ('ticket', {'Confirmed':0,'Unknown':1,'Cleanup':2,'Both':3,'Open':4})]:
        run = carry[name]; cases = older_cases[name]
        assert run['status'] == 'passed' and run['passed'] is True
        assert run['case_count'] == len(cases)
        rows = indexed(run['reference'], lambda r:(r['strategy'],r['id']),
                       {(s,c['id']) for s in STRATEGIES for c in cases})
        for case in cases:
            result = case['expected']; words = []
            if result['status'] == 'returned':
                tag = tags[result['variant']]
                words = [tag, result['primary'] if tag == 3 else result['error'] if tag else result['value'],
                         result['secondary'] if tag == 3 else 0]
            for strategy in STRATEGIES:
                assert rows[strategy,case['id']]['observed'] == dict(
                    inputs=case['inputs'],ok=result['status']=='returned',words=words,fault=None)
        entries = {c['entry'] for c in cases} if name == 'loops' else {None}
        assert set(run['native']) == {s+('-'+e if e else '')+'-'+p
            for s in STRATEGIES for e in entries for p in PROFILES}
        for strategy in STRATEGIES:
            for entry in entries:
                expected = [dict(id=c['id'],observed=c['expected']) for c in cases
                            if entry is None or c['entry'] == entry]
                for profile in PROFILES:
                    assert run['native'][strategy+('-'+entry if entry else '')+'-'+profile] == expected
    query = evidence['paired_query']
    assert query['view'] == 'public' and query['core_tools_built_from'] == evidence['core_tools_built_from']
    nominal = next(n for n in query['observed']['nominals'] if n['name'] == 'PairPos')
    assert nominal['anchor'] is None and nominal['pairedRoots'] == [
        dict(kind='nominal',name='PairRow',arguments=[])] * 2
    assert nominal['constructible'] is False and 'pairedFields' not in nominal
    procs = {p['name']:p for p in query['observed']['procedures']}
    for name in ('pair_open','pair_next'):
        formal = next(f for f in procs[name]['formals'] if f['name'] == 'pos')
        assert formal['loanFrom'] is None and formal['pairedFrom'] == ['a','b']
        assert 'loanFromAny' not in formal
    item = next(f for f in procs['pair_next']['formals'] if f['name'] == 'item')
    assert item['loanFrom'] is None and item['loanFromAny'] == ['a','b'] and 'pairedFrom' not in item
