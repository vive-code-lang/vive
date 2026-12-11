"""Check retained Surface receipts against their contracts and independent cases."""
from importlib import import_module
import json
import sys

from artifacts import ROOT, ensure
from spec_evidence import (
    check_nested_evidence, check_outcome_inference_evidence, check_owner_helper_evidence,
    check_owner_loop_evidence, check_parameter_evidence, check_retained_evidence,
    check_three_cause_evidence, check_transition_evidence,
)


def read(path):
    return json.loads((ROOT / path).read_text())


def check_bindings(profile, rules):
    """Tie each contract to the receipt that actually exercises it."""
    primary = {
        'evidence': ('VC-001', 'VC-002', 'VC-015', 'VC-016', 'VC-018', 'VC-019', 'VC-020'),
        'public_outcome_evidence': ('VC-003',),
        'nested_owner_evidence': ('VC-004',),
        'private_unit_evidence': ('VC-005',),
        'resource_module_evidence': ('VC-012',),
        'export_evidence': ('VC-013',),
    }
    for key, ids in primary.items():
        for rule in ids:
            assert rules[rule]['evidence'] == profile[key], (rule, key)
    for rule in ('VC-003', 'VC-007'):
        assert (ROOT / rules[rule]['variant_evidence']).is_file(), rule

    shared = {
        'private_unit_guide': ('VC-004',),
        'private_unit_evidence': ('VC-004', 'VC-013'),
        'named_export_evidence': ('VC-012', 'VC-013'),
        'opaque_resource_module_evidence': ('VC-004', 'VC-012', 'VC-013'),
        'loop_failure_scope': ('VC-003', 'VC-004', 'VC-011', 'VC-012', 'VC-015', 'VC-018', 'VC-019'),
        'named_word_scope': ('VC-003', 'VC-007', 'VC-011', 'VC-012', 'VC-013', 'VC-015', 'VC-018', 'VC-019', 'VC-020'),
    }
    operation_fields = {
        'operation_forwarding_': {'scope', 'guide', 'corpus', 'receiver', 'source_evidence', 'runtime_evidence'},
        'operation_body_': {'scope', 'guide', 'corpus', 'boundaries', 'source_receiver',
                            'runtime_receiver', 'source_evidence', 'runtime_evidence'},
    }
    for prefix, fields in operation_fields.items():
        assert {key.removeprefix(prefix) for key in profile if key.startswith(prefix)} == fields, prefix
    assert profile.get('nested_operation_source_evidence'), 'missing normal nested admission evidence'
    families = (*operation_fields, 'nested_operation_', 'lexical_operation_')
    for key in profile:
        if key.startswith(families):
            shared[key] = ('VC-004', 'VC-005', 'VC-011', 'VC-012', 'VC-013')
        if (key.startswith(('nested_operation_', 'lexical_operation_'))
                and key.endswith(('_guide', '_corpus', '_receiver', '_evidence'))):
            assert (ROOT / profile[key]).is_file(), key
    for key, ids in shared.items():
        for rule in ids:
            assert rules[rule].get(key) == profile[key], (rule, key)


def check_operations(profile):
    from surface.tests.operations import body_evidence
    from surface.tests.operations.retire import evidence as retire
    from surface.tests.operations.settlement.nested.source.integration import public_evidence as nested
    from surface.tests.operations.split import evidence as split
    from surface.tests.operations.whole_read.lexical.modules import evidence as lexical

    split.validate_forwarding(read(profile['operation_forwarding_source_evidence']))
    split.validate(read(profile['operation_forwarding_runtime_evidence']), surface=True)
    body_source = read(profile['operation_body_source_evidence'])
    body_runtime = read(profile['operation_body_runtime_evidence'])
    body_evidence.validate_source(body_source)
    split.validate(body_runtime, body_surface=True)
    assert body_source['source_revision'] == body_runtime['source_revision']
    nested.validate_source(read(profile['nested_operation_source_evidence']))
    tools = read(profile['lexical_operation_source_evidence'])
    lexical.validate_tools(tools)
    runs = lexical.expand(read(profile['lexical_operation_runtime_evidence']))
    assert {run['source_revision'] for run in runs.values()} == {tools['source_revision']}
    baseline = read(profile['private_unit_evidence'])
    retire.validate(baseline)
    retire.expand_reconciliation(baseline, read(profile['private_unit_reconciliation']))
    for key in ('private_unit_guide', 'private_unit_receiver', 'private_unit_peer_receiver'):
        assert (ROOT / profile[key]).is_file(), key


def check_modules(profile):
    from surface.tests import public_outcome_evidence, resource_forwarding_evidence
    from surface.tests.collections.direct import evidence as instances
    from surface.tests.collections.opaque import evidence as opaque
    from surface.tests.inference.contexts import evidence as inference
    from surface.tests.modules import evidence as modules
    from surface.tests.modules.forwarders import evidence as forwarders
    from surface.tests.modules.lexical import evidence as lexical
    from surface.tests.modules.outcomes import evidence as outcomes
    from surface.tests.modules.resources import evidence as resources

    named = import_module('surface.tests.named-exports.evidence')
    records = named.expand(read(profile['named_export_evidence']))
    for cohort in ('qualified', 'reconciled', 'expanded_core'):
        assert set(records[cohort]) == {'clang', 'gcc'}
        for run in records[cohort].values():
            named.validate(run)
    named.validate_compatibility(records['compatibility'])

    records = opaque.expand(read(profile['opaque_resource_module_evidence']))
    assert set(records['vector']) == {'clang', 'gcc'}
    for run in records['vector'].values():
        opaque.validate_vector(run)
    opaque.validate_peer(records['peer'])
    opaque.validate_forgery(records['forgery'])
    for key in ('explicit_instance_evidence', 'explicit_instance_reconciliation'):
        records = instances.expand(read(profile[key]))
        assert set(records['qualified']) == {'clang', 'gcc'}
        for run in records['qualified'].values():
            instances.validate(run)
    modules.validate(read(profile['module_evidence']))
    modules.validate(read(profile['module_edit_evidence']), edited=True)
    lexical.validate(read(profile['module_lexical_evidence']))
    outcomes.validate(read(profile['module_outcome_evidence']))
    resources.validate(read(profile['resource_module_evidence']))
    resources.validate_emissions(read(profile['resource_module_emissions']))
    public_outcome_evidence.validate(read(profile['public_outcome_evidence']))
    resource_forwarding_evidence.validate(read(profile['resource_forwarding_evidence']))
    forwarders.validate(read(profile['static_forwarding_evidence']))
    inference.validate(read(profile['inference_context_evidence']))
    inference.validate(read(profile['inference_assignment_evidence']), isolated=True)


def check_scalar(profile):
    evidence = read(profile['evidence'])
    assert evidence['passed'] and evidence['status'] == 'passed' and evidence['profile'] == 'scalar-0'
    assert evidence['controls']['source_edit_changes_behavior'] and evidence['controls']['cosmetic_edit_preserves_behavior']
    assert evidence['controls']['public_cli_run_build_rejection_trap'] == 'passed'
    assert len(evidence['controls']['mutation_controls']) == 2
    assert len(evidence['cases']) == evidence['expected_cases'] and evidence['cases'], 'incomplete Surface gate'
    for case in evidence['cases']:
        assert case['status'] == 'passed' and set(case['outcomes']) == {'reference', 'native-O0', 'native-O2'}
        assert all(value == case['expected'] for value in case['outcomes'].values()), 'Surface behavior mismatch'
    exports = read(profile['export_evidence'])
    assert exports['passed'] and exports['status'] == 'passed' and exports['profile'] == 'scalar-0-direct-word'
    assert len(exports['cases']) == exports['expected_cases'] and exports['cases'], 'incomplete Surface export gate'
    for case in exports['cases']:
        assert set(case['outcomes']) == {'reference-clang', 'reference-gcc', 'native-clang', 'native-gcc'}
        assert all(value == case['expected'] for value in case['outcomes'].values()), 'Surface export behavior mismatch'
    results = read(profile['result_evidence'])
    assert results['passed'] and results['status'] == 'passed' and results['profile'] == 'scalar-0-returned-results'
    assert results['independent_inputs'] == 131 and results['strategies'] == ['inline', 'shared']
    assert results['native_profiles'] == ['O0', 'O2', 'sanitized'] and len(results['runs']) == 2
    for run in results['runs']:
        assert run['status'] == 'passed' and run['reference_observations'] == 262 and run['native_observations'] == 786
        assert run['wrong_tag_mutation']['wrong_tag_detected'] and run['source_edit']['changed_payload_detected']
    structured = read(profile['structured_outcome_evidence'])
    assert structured['passed'] and structured['status'] == 'passed' and structured['profile'] == 'scalar-0-named-outcomes'
    assert structured['merged_core_replay']['runs'] and all(run['status'] == 'passed' for run in structured['merged_core_replay']['runs'])
    for key in ('propagation_evidence', 'core_library_evidence', 'core_library_singleton_evidence'):
        data = read(profile[key])
        assert data['status'] == 'passed' and len(data['cases']) == data['case_count']
        assert data['generated_from_surface'] and data['strategies'] == ['inline', 'shared']
        for run in data['runs'].values():
            assert run['passed'] and run['status'] == 'passed'
            assert sum(case['cases'] for case in run['runs']) == data['case_count'] * 2
            assert all(case['reference'] == 'passed' and
                       case['native'] == dict.fromkeys(('O0', 'O2', 'sanitized'), 'passed')
                       for case in run['runs'])


def check_owners(profile):
    owners = read(profile['owner_evidence'])
    owner_cases = read('surface/tests/resources/exit-policy.json')['cases']
    assert owners['status'] == 'passed' and owners['generated_from_surface']
    assert owners['cases'] == owner_cases and owners['case_count'] == len(owner_cases) == 13
    assert set(owners['runs']) == {'clang', 'gcc'}
    for run in owners['runs'].values():
        assert run['status'] == 'passed' and len(run['reference']) == 26
        assert len(run['native']) == 6
        for observations in run['native'].values():
            assert [r['observed'] for r in observations] == [c['expected'] for c in owner_cases]
    assert owners['later_holdouts']['status'] == 'passed'
    direct = read(profile['owner_direct_evidence'])
    assert direct['status'] == 'passed' and direct['generated_from_surface']
    assert all(run['status'] == 'passed' for run in direct['runs'].values())
    assert len(direct['runs']['mapping-final']['controls']) == 6
    parameters = read(profile['outcome_parameter_evidence'])
    parameter_cases = read('surface/tests/parameters/cases.json')['cases']
    assert len(parameter_cases) == 176
    check_parameter_evidence(parameters, parameter_cases, owner_cases)
    check_outcome_inference_evidence(read(profile['outcome_inference_evidence']),
        parameter_cases, read('surface/tests/inference/outcomes/cases.json'),
        read('surface/tests/parameters/rejections.json')['cases'])
    check_three_cause_evidence(read(profile['three_cause_evidence']),
        read('surface/tests/structured/three-causes/cases.json'))
    resource_cases = ROOT / 'surface/tests/resources'
    loops = read(resource_cases / 'loops/cases.json')['cases']
    check_nested_evidence(read(profile['nested_owner_evidence']),
        read(resource_cases / 'nested/cases.json')['cases'],
        read(resource_cases / 'nested/join-cases.json')['cases'],
        read(resource_cases / 'nested/rejections.json')['cases'],
        dict(helpers=owner_cases, loops=loops,
             ticket=read(resource_cases / 'commit-ticket/cases.json')['cases']))
    transitions = read(profile['owner_transition_evidence'])
    transition_cases = read('surface/tests/transitions/outcomes/cases.json')['cases']
    transition_refusals = read('surface/tests/transitions/outcomes/rejections.json')['cases']
    check_transition_evidence(transitions, transition_cases, transition_refusals)
    retained = read(profile['retained_owner_evidence'])
    retained_cases = read('surface/tests/transitions/retained/cases.json')['additional_cases']
    retained_refusals = read('surface/tests/transitions/retained/rejections.json')['cases']
    check_retained_evidence(retained, transition_cases + retained_cases, retained_refusals,
                            read('surface/tests/transitions/retained/guard-cases.json')['cases'])
    check_owner_helper_evidence(read(profile['owner_helper_evidence']),
                                owner_cases, read('surface/tests/resources/helpers/rejections.json')['cases'])
    check_owner_loop_evidence(read(profile['owner_loop_evidence']), loops,
                              read(resource_cases / 'loops/rejections.json')['cases'], owner_cases)


def check_scopes(profile):
    scope_runtime = import_module('surface.tests.resources.failure-scope.evidence')
    scope_tools = import_module('surface.tests.resources.failure-scope.loader_evidence')
    scope_tools.validate_normal(read(profile['failure_scope_tools_evidence']))
    modules = import_module('surface.tests.resources.failure-scope.modules.evidence')
    module_scope = profile['module_failure_scope']
    modules.validate(read(module_scope['runtime']), normal=True)
    modules.validate_controls(read(module_scope['controls']), normal=True)
    modules.validate_edit_runtime(read(module_scope['edits']))
    loop_scope = profile['loop_failure_scope']
    for key in ('proposal', 'guide', 'corpus', 'tool_receiver', 'runtime_receiver', 'freshness_receiver', 'artifact_receiver', 'prechange'):
        assert (ROOT / loop_scope[key]).is_file(), key
    loop_tools = import_module('surface.tests.resources.failure-scope.loops.admission.evidence')
    loop_runtime = import_module('surface.tests.resources.failure-scope.loops.evidence')
    loop_records = ROOT / loop_scope['records']
    loop_tools.validate_closed(read(loop_scope['prechange']))
    loop_tools.validate_normal(read(loop_records / 'public-tools.json'))
    loop_tools.validate_freshness(read(loop_records / 'freshness.json'))
    loop_tools.validate_artifacts(read(loop_records / 'artifacts.json'))
    for name in ('runtime', 'malformed', 'narrow', 'shadow', 'nested', 'wrong-break', 'wrong-shadow', 'wrong-nested', 'explicit'):
        loop_runtime.validate(read(loop_records / f'{name}.json'))
    for key in ('failure_scope_runtime_evidence', 'failure_scope_neighbors_evidence'):
        scope_runtime.validate_normal(read(profile[key]))
    word_scope = profile['named_word_scope']
    for key in ('guide', 'corpus', 'source_profile', 'tools_receiver', 'host_receiver', 'runtime_receiver', 'declarations_receiver'):
        assert (ROOT / word_scope[key]).is_file(), key
    word_records = ROOT / word_scope['records']
    for module, key in (('candidate_tool_evidence', 'tools_evidence'), ('candidate_host_evidence', 'host_evidence'),
                        ('normal_runtime_evidence', 'runtime_evidence'), ('normal_declaration_evidence', 'declarations_evidence')):
        receiver = import_module('surface.tests.libraries.multi-output.admission.' + module)
        receiver.validate(read(word_records / word_scope[key]))


def check_evidence(manifest, grammar):
    ensure('research')
    sys.path.insert(0, str(ROOT))
    profile = manifest['surface_development_profile']
    check_bindings(profile, {rule['id']: rule for rule in manifest['contracts']})
    check_operations(profile)
    check_modules(profile)
    check_scalar(profile)
    check_owners(profile)
    check_scopes(profile)
    corpus = profile['operation_body_corpus']
    for case in read(corpus)['positive']:
        grammar.check_example(case['source'], f"{corpus}#{case['id']}")
    for key in ('private_unit_corpus', 'structured_outcome_corpus', 'propagation_corpus',
                'core_library_corpus', 'core_library_singleton_corpus', 'owner_corpus', 'owner_direct_corpus',
                'outcome_parameter_corpus', 'owner_transition_corpus', 'retained_owner_corpus',
                'owner_helper_corpus', 'owner_loop_corpus'):
        grammar.check_example((ROOT / profile[key]).read_text(), profile[key])
