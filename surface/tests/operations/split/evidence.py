"""Validate split-control receipts against independent literal outcomes."""
import json
from copy import deepcopy
from pathlib import Path
import re

from surface.tests.operations.retire.evidence import commands, passed

HERE = Path(__file__).resolve().parent

if not __debug__:
    raise RuntimeError('evidence validation requires Python assertions; do not use -O or PYTHONOPTIMIZE')


def expand_literal(baseline, record):
    """Reconstruct the separately executed literal run without duplicate receipts."""
    assert record['schema_version'] == 1 and record['format'] == 'split-literal-identical-receipts'
    assert record['base_record'] == 'surface-operation-split-compact.json'
    assert re.fullmatch(r'[0-9a-f]{40}', record['source_and_tools'])
    validate(baseline, compact=True)
    result = deepcopy(baseline)
    result.update(source_revision=record['source_and_tools'], core_tools_built_from=record['source_and_tools'],
        source_kind='literal hand-Core split-result control; Surface candidate not compiled')
    validate(result, literal=True)
    return result


def expand_roles(baseline, record):
    """Reconstruct an actually executed role-plan run with identical receipts."""
    assert record['schema_version'] == 1 and record['format'] == 'branch-role-identical-receipts'
    assert record['base_record'] == 'surface-operation-branch-plan.json'
    assert re.fullmatch(r'[0-9a-f]{40}', record['source_and_tools'])
    validate(baseline, composition_plan=True)
    result = deepcopy(baseline)
    result.update(source_revision=record['source_and_tools'], core_tools_built_from=record['source_and_tools'],
        source_kind='generated closed selected-role plan; no Surface body admission')
    validate(result, role_plan=True)
    return result


def validate(run, *, planned=False, surface=False, compact=False, literal=False, composition=False, composition_plan=False, role_plan=False, body_probe=False, composition_compact=False, continuation=False, body_surface=False, nested_source=None, nested_module=False, public_source=False):
    assert sum((planned, surface, compact, literal, composition, composition_plan, role_plan, body_probe, composition_compact, body_surface, bool(nested_source))) <= 1
    assert not continuation or body_probe
    assert run['status'] == 'passed' and not run['working_changes']
    assert re.fullmatch(r'[0-9a-f]{40}', run['source_revision'])
    assert run['source_revision'] == run['core_tools_built_from']
    assert nested_source in (None,'flat','helper','helper-refusal')
    if public_source:
        assert nested_source in ('helper','helper-refusal') and not nested_module
        assert run['entry_route']=='normal public CLI'
    elif nested_module:
        assert nested_source in ('helper','helper-refusal')
        assert run['entry_route']=='modules.load(experimental_nested=True)'
    else:assert 'entry_route' not in run
    assert run['source_kind'] == (f'public nested compatibility: {nested_source}' if public_source else
                                 f'experimental module nested compatibility: {nested_source}; public loader unchanged' if nested_module else
                                 f'nested compatibility source: {nested_source}; public loader unchanged' if nested_source else
                                 'generated Surface private operation body' if body_surface else
                                 'generated Surface private operation forwarding' if surface else
                                 'compact hand-Core branch composition; Surface body not implemented' if composition_compact else
                                 ('experimental direct-continuation source probe; outside public Surface loader' if continuation
                                  else 'experimental explicit source-body probe; outside public Surface loader') if body_probe else
                                 'generated closed selected-role plan; no Surface body admission' if role_plan else
                                 'generated internal branch plan; no Surface body admission' if composition_plan else
                                 'hand-Core branch composition; Surface body not implemented' if composition else
                                 'literal hand-Core split-result control; Surface candidate not compiled' if literal else
                                 'concise hand-Core split-result control; Surface candidate not compiled' if compact else
                                 'generated internal literal plan; no Surface source admission' if planned
                                 else 'hand-Core split-result control; Surface candidate not compiled')
    assert (run['reference_observations'], run['native_observations']) == (6, 48)
    assert (run['mutant_reference_observations'], run['mutant_native_observations']) == (18, 18)
    corpus = json.loads((HERE/'cases.json').read_text())
    assert run['admitted_policy_mutants'] == list(corpus['mutants'])
    receipts = commands(run, 'label')
    expected_receipts = {'clang-version', 'gcc-version'}
    for name in expected_receipts: passed(receipts[name])
    if body_probe:
        source_corpus = json.loads((HERE.parent/'composition'/('continuation-source.json' if continuation else 'body-source.json')).read_text())
        rows = run['body_sources']
        for kind in ('positive', 'negative'):
            assert [r['id'] for r in rows[kind]] == [c['id'] for c in source_corpus[kind]]
        for row, case in zip(rows['positive'], source_corpus['positive']):
            name = 'body-source-'+case['id']; expected_receipts.add(name); passed(receipts[name])
            assert receipts[name]['argv'] == ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check',
                                              '$RUNS/baseline/'+case['id']+'.core.vive']
            contract = row['contract']
            assert contract['experimental'] is True and contract['public'] is False
            assert contract.get('source_form', 'explicit') == ('continuation' if continuation else 'explicit')
            assert contract['bound_literals'] == {'value': 0}
            expected_ok = ['slot', 'observed', 'late'] if case['plan'] == 'existing explicit branch positive' else ['slot', 'data', 'late']
            expected_err = ['slot', 'both', 'hint'] if case['id'] == 'extra-refusal-word' else ['slot', 'both']
            assert contract['ordinary_exits'] == {'ok': expected_ok, 'err': expected_err}
            for edge, names in (('entry', ['slot', 'both', 'notice']), ('ok', expected_ok), ('err', expected_err)):
                assert [f['name'] for f in contract['roles'] if f[edge]] == names
            assert row['source_map'] and all(m['source'] == case['id']+'.body.vive' for m in row['source_map'])
        for row, case in zip(rows['negative'], source_corpus['negative']):
            diagnostic = row['diagnostic']
            assert (diagnostic['code'], diagnostic['line'], diagnostic['source']) == (
                case['code'], case['line'], case['id']+'.body.vive')
            assert diagnostic['column'] > 0 and diagnostic['message']
        name = 'body-public-cli'; expected_receipts.add(name)
        assert receipts[name]['exit_code'] == 2 and not receipts[name]['stdout']
        code = run.get('body_public_cli_diagnostic', 'S_SYNTAX')
        if 'body_public_cli_diagnostic' in run:
            assert code == ('S_LIBRARY' if continuation else 'S_BODY_SCOPE')
        assert json.loads(receipts[name]['stderr'])['diagnostic']['code'] == code
    if planned or composition_plan or role_plan:
        expected_receipts.add('provider-query')
        query = receipts['provider-query']; passed(query)
        assert 'core-api' in query['argv'] and '--within' not in query['argv']
        interface = json.loads(query['stdout'])
        procedures = {proc['name']: proc for proc in interface['procedures']}
        assert 'fixture_ready' not in procedures and 'decode_target' not in procedures
        roles = json.loads((HERE.parent/'source/roles.json').read_text())['procedures']['target_first']
        assert {edge: [f['name'] for f in procedures['target_first']['formals'] if f[edge]]
                for edge in roles} == roles
    groups = set()
    for label in ('baseline', *corpus['mutants']):
        if nested_source:
            name=label+'-nested-query';expected_receipts.add(name);query=receipts[name];passed(query)
            assert query['argv']==['$VIVE_ROOT/surface/vive','core-api','$RUNS/'+label+'/protocol.vive',
                                   '--core-query','compiled','--lake','$LAKE']
            procedures={p['name']:p for p in json.loads(query['stdout'])['procedures']}
            assert not {'fixture_ready','decode_target'} & procedures.keys()
            expected_roles=json.loads((HERE.parent/'source/roles.json').read_text())['procedures']['target_first']
            assert {edge:[f['name'] for f in procedures['target_first']['formals'] if f[edge]]
                    for edge in expected_roles}==expected_roles
            if nested_source!='flat':
                assert procedures['fixture_choice']==dict(name='fixture_choice',params=[],keyParams=[],orderParams=[],
                    formals=[dict(name='slot',ty={'kind':'slice','element':{'kind':'word'}},entry=True,ok=True,err=True,loanFrom=None)])
            else:assert 'fixture_choice' not in procedures
            contract=run['derived_contracts'][label]
            assert contract['public'] is False
            if public_source:
                directory='$RUNS/'+label;path=directory+'/protocol.vive';authored=directory+'/client.nested.vive'
                def public_receipt(suffix,argv):
                    key=label+suffix;expected_receipts.add(key);record=receipts[key];passed(record)
                    assert record['argv']==argv
                    return record
                checked=public_receipt('-surface-check',['$VIVE_ROOT/surface/vive','check',authored,
                    '--core-library',path,'--core-query','compiled','--lake','$LAKE'])
                checked=json.loads(checked['stdout'])
                assert checked['private_unit_profile']=='private-nested-operation-continuation'
                assert checked['core_admission']=='not-run'
                emitted=public_receipt('-surface-emit',['$VIVE_ROOT/surface/vive','emit-core-unit',authored,
                    '--entry','finish','--core-library',path,'--core-query','compiled','--lake','$LAKE',
                    '--output',directory+'/emitted.vive','--map',directory+'/client.map.json'])
                assert emitted['stdout']==''
                python=receipts[label+'-surface-context']['argv'][0]
                assert re.fullmatch(r'python(?:\d+(?:\.\d+)*)?',Path(python).name)
                context=public_receipt('-surface-context',[python,'$VIVE_ROOT/surface/tools/context.py',authored,
                    '--entry','finish','--format','structured','--core-library',path,'--lake','$LAKE'])
                context=json.loads(context['stdout'])
                assert context['functions']['finish']==contract and context['boundaries']['core_admission']=='not-run'
                assert not contract.get('experimental',False) and contract['admission']=='private-nested-operation-continuation'
                assert contract['result_fields']==[]
            else:assert contract['experimental'] is True
            if nested_module:
                assert contract['admission']=='experimental-private-nested-continuation'
                assert contract['cleanup']=='no synthesized trap, cancellation, wait or finalizer'
            if not public_source:assert contract['source_form']=='scoped-row'
            assert contract['source_target']=='core.target_first'
            assert contract['bound_literals']=={'value':1 if label=='wrong-local-value' else 0}
            assert contract['identity_forwarded_exits']==['err']
            assert contract['ordinary_exits']=={'ok':['slot','observed','late'],'err':['slot','both']}
            roles=contract['roles']
            assert [f['name'] for f in roles]==['slot','both','notice','observed','late']
            assert [f['core_type'] for f in roles]==['slice<word>','Read<Both>','Receipt<Target>','word','LateAck']
            assert [f['anchor'] for f in roles]==[None,'slot','slot',None,'slot']
            for edge,names in [('entry',['slot','both','notice']),*contract['ordinary_exits'].items()]:
                assert [f['name'] for f in roles if f[edge]]==names
            maps=run['source_maps'][label]
            assert {m['line'] for m in maps}==({2,3,4,5,6} if nested_source=='flat' else {2,3,4,5,6,7})
            assert all(m['source']=='client.nested.vive' and m['column']>0 for m in maps)
            assert [m['core_line'] for m in maps]==list(range(4,4+len(maps)))
        if body_probe:
            name = label+'-body-query'; expected_receipts.add(name); query = receipts[name]; passed(query)
            assert query['argv'][:3] == ['$VIVE_ROOT/surface/vive', 'core-api', '$RUNS/'+label+'/protocol.vive']
            assert '--within' not in query['argv']
            procedures = {p['name']: p for p in json.loads(query['stdout'])['procedures']}
            assert not {'fixture_ready', 'decode_target'} & procedures.keys()
            expected_roles = json.loads((HERE.parent/'source/roles.json').read_text())['procedures']['target_first']
            assert {edge: [f['name'] for f in procedures['target_first']['formals'] if f[edge]]
                    for edge in expected_roles} == expected_roles
            contract = run['derived_contracts'][label]
            assert contract['public'] is False and contract['experimental'] is True
            assert contract.get('source_form', 'explicit') == ('continuation' if continuation else 'explicit')
            assert contract['source_target'] == 'core.target_first'
            assert contract['bound_literals'] == {'value': 1 if label == 'wrong-local-value' else 0}
            assert contract['identity_forwarded_exits'] == ['err']
            assert contract['ordinary_exits'] == {'ok': ['slot', 'observed', 'late'], 'err': ['slot', 'both']}
            assert [f['name'] for f in contract['roles']] == ['slot', 'both', 'notice', 'observed', 'late']
            assert [f['core_type'] for f in contract['roles']] == ['slice<word>', 'Read<Both>', 'Receipt<Target>', 'word', 'LateAck']
            for edge, names in (('entry', ['slot', 'both', 'notice']), ('ok', ['slot', 'observed', 'late']), ('err', ['slot', 'both'])):
                assert [f['name'] for f in contract['roles'] if f[edge]] == names
            for role in ('both', 'notice', 'late'):
                assert next(f for f in contract['roles'] if f['name'] == role)['anchor'] == 'slot'
            maps = run['source_maps'][label]
            assert {m['line'] for m in maps} == ({2, 3, 4, 5, 6} if continuation else {2, 4, 5, 6, 7})
            assert all(m['source'] == 'client.body.vive' and m['column'] > 0 for m in maps)
            assert [m['core_line'] for m in maps] == list(range(4, 4+len(maps)))
        if surface or body_surface:
            name = label+'-surface'; expected_receipts.add(name); passed(receipts[name])
            argv = receipts[name]['argv']
            assert argv[:3] == ['$VIVE_ROOT/surface/vive', 'emit-core-unit', '$RUNS/'+label+'/client.surface.vive']
            assert 'emit-core-unit' in argv and '--within' not in argv
            assert argv[argv.index('--entry')+1] == 'finish'
            assert argv[argv.index('--core-library')+1] == '$RUNS/'+label+'/protocol.vive'
            assert argv[argv.index('--output')+1] == '$RUNS/'+label+'/client.vive'
        if body_surface:
            name = label+'-surface-context'; expected_receipts.add(name); passed(receipts[name])
            argv = receipts[name]['argv']
            assert argv[1:3] == ['$VIVE_ROOT/surface/tools/context.py', '$RUNS/'+label+'/client.surface.vive']
            context = json.loads(receipts[name]['stdout'])
            contract = run['derived_contracts'][label]
            assert contract == context['functions']['finish']
            assert context['validation'] == 'surface-check-passed'
            assert context['boundaries']['core_admission'] == 'not-run'
            assert contract['public'] is False and contract['admission'] == 'private-operation-continuation'
            assert contract['source_form'] == 'continuation' and contract['source_target'] == 'core.target_first'
            assert contract['body'] == 'private operation continuations'
            assert contract['bound_literals'] == {'value': 1 if label == 'wrong-local-value' else 0}
            assert contract['ordinary_exits'] == {'ok': ['slot','observed','late'], 'err': ['slot','both']}
            assert contract['identity_forwarded_exits'] == ['err']
            fields = contract['roles']
            assert [f['name'] for f in fields] == ['slot','both','notice','observed','late']
            assert [f['core_type'] for f in fields] == ['slice<word>','Read<Both>','Receipt<Target>','word','LateAck']
            assert [f['anchor'] for f in fields] == [None,'slot','slot',None,'slot']
            for edge, roles in [('entry',['slot','both','notice']), *contract['ordinary_exits'].items()]:
                assert [f['name'] for f in fields if f[edge]] == roles
            maps = run['source_maps'][label]
            assert {m['line'] for m in maps} == {2,3,4,5,6}
            assert all(m['source']=='client.surface.vive' and m['column']>0 for m in maps)
            assert [m['core_line'] for m in maps] == list(range(4,4+len(maps)))
        wanted_disagreements = [] if label == 'baseline' else corpus['mutants'][label]
        for suffix in ('-check', '-reference', '-export'):
            name = label+suffix; expected_receipts.add(name); passed(receipts[name])
        name = label+'-reference'; groups.add(name)
        rows = run['observations'][name]
        assert len(rows) == len(corpus['cases'])
        assert [json.loads(line) for line in receipts[name]['stdout'].splitlines()] == rows
        disagreements = []
        for case, observed in zip(corpus['cases'], rows):
            assert observed['ok'] and observed['fault'] is None and observed['inputs'] == case['inputs']
            if observed['words'] != case['words']: disagreements.append(case['id'])
        assert disagreements == wanted_disagreements
        for profile in (('clang_O0', 'clang_O2', 'gcc_O2', 'sanitized') if label == 'baseline' else ('clang_O2',)):
            stem = label+'-'+profile; groups.add(stem)
            cc = stem+'-cc'; expected_receipts.add(cc); passed(receipts[cc])
            if profile == 'sanitized':
                assert {'-fsanitize=address,undefined', '-fno-sanitize-recover=all'} <= set(receipts[cc]['argv'])
            actual_rows, disagreements = [], []
            for denied in ((0, 1) if label == 'baseline' else (0,)):
                for case in corpus['cases']:
                    name = stem+'-'+case['id']+'-'+str(denied)
                    expected_receipts.add(name); passed(receipts[name])
                    observed = json.loads(receipts[name]['stdout'])
                    expected = corpus['allocation_denied'] if denied else dict(
                        ok=True, words=case['words'], **corpus['allocation_allowed'])
                    if label == 'baseline': assert observed == expected
                    else:
                        assert observed['ok'] and {k:v for k,v in observed.items() if k != 'words'} == {
                            k:v for k,v in expected.items() if k != 'words'}
                        if observed['words'] != case['words']: disagreements.append(case['id'])
                    actual_rows.append(dict(case=case['id'], denied=denied, observed=observed))
            assert run['observations'][stem] == actual_rows
            assert disagreements == wanted_disagreements
    assert set(receipts) == expected_receipts and set(run['observations']) == groups
    if body_probe or nested_source:
        assert set(run['source_maps']) == set(run['derived_contracts']) == {'baseline', *corpus['mutants']}


def validate_forwarding(run):
    """Admission receipts remain distinct from the independently observed runtime."""
    assert run['status'] == 'passed' and not run['working_changes']
    assert re.fullmatch(r'[0-9a-f]{40}', run['source_revision'])
    assert run['source_revision'] == run['core_tools_built_from']
    assert run['source_kind'] == 'public CLI private operation forwarding admission; no runtime execution'
    corpus = json.loads((HERE/'forwarding-source.json').read_text())
    assert run['source_positive'] == [c['id'] for c in corpus['positive']]
    assert run['source_rejections'] == [c['id'] for c in corpus['negative']]
    receipts = commands(run, 'label'); expected = set(); mapped = set()
    core_inputs = [tuple(r['argv']) for r in receipts.values()
                   if r['argv'][:2] == ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check']]
    assert len(core_inputs) == len(set(core_inputs)), 'each Core case must retain a separate input file'
    for case in corpus['positive']:
        name = case['id']+'-source'; expected.add(name); passed(receipts[name])
        assert json.loads(receipts[name]['stdout'])['core_admission'] == 'not-run'
        if case['id'] == 'legacy-core-import': continue
        mapped.add(case['id'])
        for suffix in ('-emit', '-core', '-api'):
            name = case['id']+suffix; expected.add(name); passed(receipts[name])
        assert json.loads(receipts[case['id']+'-api']['stdout'])['functions'] == {}
        locations = run['source_maps'][case['id']]
        assert locations and all(p['line'] == 2 and p['source'] == 'client.vive' for p in locations)
    assert set(run['source_maps']) == mapped
    for case in corpus['negative']:
        for suffix in ('-source', '-emit'):
            name = case['id']+suffix; expected.add(name); receipt = receipts[name]
            assert receipt['exit_code'] == 2
            assert json.loads(receipt['stderr'])['diagnostic']['code'] == case['diagnostic']
    for name in ('forwarder-positive', 'exact-root-positive', 'writeback-provider',
                 'writeback-surface', 'writeback-core'):
        expected.add(name); passed(receipts[name])
    boundary = ['private-api', 'private-emit-core', 'private-emit-core-export',
                'private-emit-core-export-shared', 'raw-host-export', 'private-core-client', 'different-root',
                'literal-to-written-word']
    assert run['boundary_rejections'] == boundary
    for name in boundary:
        expected.add(name); receipt = receipts[name]
        if name in boundary[:4]:
            assert receipt['exit_code'] == 2
            assert json.loads(receipt['stderr'])['diagnostic']['code'] == 'S_ENTRY'
        else:
            assert receipt['exit_code'] == 1
            if name == 'raw-host-export': assert 'slice' in receipt['stderr'] or 'word' in receipt['stderr']
            elif name == 'private-core-client':
                assert "procedure 'surface_finish' is private to its module" in receipt['stderr']
            elif name == 'literal-to-written-word':
                assert 'requires a verified read-only scalar parameter' in receipt['stderr']
            else: assert 'belongs to a different view' in receipt['stderr']
    assert set(receipts) == expected
