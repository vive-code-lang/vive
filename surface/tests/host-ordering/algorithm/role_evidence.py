"""Strict receipts for six correct role cases and ten separate routing mutants.

Answers come only from the frozen packet. Host transport and declaration/API
checks are reused trusted infrastructure, not an independent ordering oracle.
"""
from copy import deepcopy
from functools import lru_cache
from importlib import import_module
from pathlib import Path
import re

a = import_module('surface.tests.host-ordering.algorithm.accessor_evidence')
require, same, decode, unique = a.require, a.same, a.decode, a.unique
ROOT, CORE, BASE = a.ROOT, a.CORE, a.BASE
SOURCE, PROVIDER, HOST, OLD_PLAN = a.SOURCE, a.PROVIDER, a.HOST, a.OLD_PLAN
PLAN = BASE + 'accessor-role-plan.json'
FREEZES = {PLAN: 'b797eb3703cc7da7f954e6768930aa1f5181b4c2', **a.FREEZES}
DEPENDENCIES = (*a.DEPENDENCIES, PLAN, BASE + 'role_evidence.py', BASE + 'run_roles.py')
INITIALIZERS = a.INITIALIZERS
COUNTS = dict(commands=107, correct_units=2, correct_Reference=12, correct_native=24, correct_builds=4,
              admitted_mutants=10, mutant_Reference=10, mutant_native=10, mutant_builds=10)
PASSED = 'passed-six-role-cases-and-ten-admitted-routing-mutants'


from surface.tests.cross_layer.native_commands import interface_command

@lru_cache(maxsize=9)
def frozen(path):
    require(path in FREEZES, 'unreviewed role input')
    return a.rt.git_read('show', FREEZES[path] + ':' + path)


def contracts():
    return [decode(frozen(path)) for path in (PLAN, a.PLAN, OLD_PLAN)]


def units(plan, wrapper_plan):
    wrapper = next(w for w in wrapper_plan['wrappers'] if w['entry'] == 'compare_names')
    a.observer._roles(wrapper)
    same(plan['subject']['parameters'], wrapper['api']['parameters'], 'role parameter contract changed')
    same(plan['subject']['rust_signature'], wrapper['rust_signature'], 'role carrier changed')
    cases = unique(plan['cases'], lambda r: r['id'], 'role case')
    hosts = unique(plan['inputs'], lambda r: r['id'], 'role input')
    require(len(cases) == 6 and len(hosts) == 1, 'changed role cohort')
    rows = [dict(id=row['id'], words=deepcopy(row['words']), order=deepcopy(hosts[row['input']]['order']),
                 index=deepcopy(hosts[row['input']]['index'])) for row in cases.values()]
    a.observer.render_observer(wrapper, rows)
    family = plan['permutation_witnesses']; witness = family['witness']
    same(cases[witness]['public'], family['expected_correct_public'], 'changed positive witness')
    permutations = family['nonidentity']; require(len(permutations) == 5, 'wrong routing mutant count')
    require(len({tuple(p['argument_order']) for p in permutations}) == 5, 'duplicate role permutation')
    correct = [dict(id=style, style=style, cohort='correct', core_relative=style + '/generated.vive',
                    wrapper=deepcopy(wrapper), rows=deepcopy(rows)) for style in ('inline', 'shared')]
    mutants = []
    for parent in correct:
        for mutation in permutations:
            order = mutation['argument_order']
            require(sorted(order) == ['condition', 'field', 'segment'] and order != plan['subject']['role_order'], 'invalid routing permutation')
            name = mutation['equivalent_input_case'].removeprefix('roles-').removesuffix('-differ')
            require(re.fullmatch('[012]{3}', name) is not None, 'invalid mutant path component')
            same(mutation['predicted_public'], cases[mutation['equivalent_input_case']]['public'], 'mutant prediction changed')
            require(mutation['predicted_public'] != family['expected_correct_public'], 'mutant has no distinguishing witness')
            mutants.append(dict(id=parent['id'] + '-mutant-' + name, style=parent['style'], cohort='mutant',
                parent=parent['id'], core_relative=parent['id'] + '/mutant-' + name + '.vive',
                wrapper=deepcopy(wrapper), rows=[deepcopy(r) for r in rows if r['id'] == witness], mutation=deepcopy(mutation)))
    return correct + mutants


def mutate_core(text, order):
    """Change exactly one call's scalar roles inside the sole surface_export."""
    require(type(text) is str and text.endswith('\n'), 'missing complete parent Core')
    require(sorted(order) == ['condition', 'field', 'segment'] and order != ['condition', 'segment', 'field'], 'invalid mutation order')
    lines = text.splitlines(keepends=True)
    heads = [i for i, line in enumerate(lines) if re.match(r'^(?:private )?proc ', line)]
    ends = [i for i, line in enumerate(lines) if line == 'end\n']
    require(len(heads) == len(ends) == 1 and heads[0] < ends[0] and lines[heads[0]].startswith('proc surface_export in '), 'ambiguous selected procedure')
    calls = [i for i, line in enumerate(lines) if re.match(r'\s*call\s+', line)]
    require(len(calls) == 1 and heads[0] < calls[0] < ends[0], 'ambiguous selected call')
    i = calls[0]; before = lines[i]
    match = re.fullmatch(r'(  call host_names_equal )((?:v[0-9]+ ){5}v[0-9]+)( -> b[0-9]+ b[0-9]+\n)', before)
    require(match is not None, 'changed selected call spelling/arity')
    operands = match.group(2).split(' ')
    require(len(set(operands)) == 6 and lines[i - 1] == '  drop ' + operands[5] + '\n', 'aliased operands or nonvacant provider result')
    selected = dict(zip(('condition', 'segment', 'field'), operands[2:5]))
    after = match.group(1) + ' '.join([*operands[:2], *(selected[name] for name in order), operands[5]]) + match.group(3)
    lines[i] = after
    return ''.join(lines), dict(line=i + 1, before=before, after=after, argument_order=list(order))


def public_answer(item, identity, plan):
    if item['cohort'] == 'mutant':
        same(identity, plan['permutation_witnesses']['witness'], 'wrong mutant witness')
        return deepcopy(item['mutation']['predicted_public'])
    return deepcopy(next(row['public'] for row in plan['cases'] if row['id'] == identity))


def reference_expected(item, plan):
    return [dict(id=row['id'], **public_answer(item, row['id'], plan), fault=None, allocations=0,
                 owners_created=0, owners_released=[], elements_held=0,
                 byte_regions=a.rt.transport.text_regions(row['inputs'])) for row in a.reference_inputs(item)]


def native_expected(item, row, plan):
    return dict(**public_answer(item, row['id'], plan), allocations=dict(alloc=0, alloc_zeroed=0, realloc=0, dealloc=0), unchanged_input=True)


def check_context(answer, wrapper_plan, old_plan, source_object):
    wrapper = next(w for w in wrapper_plan['wrappers'] if w['entry'] == 'compare_names')
    for key, value in dict(profile='scalar-0-readonly-host', validation='surface-check-passed', module='host_accessor_wrappers',
        entry='compare_names', revision=source_object, domains={'Count': [0, 4294967295]},
        sums={'BitRead': [['Err', []], ['Ok', ['Bool']]]}, hosts=old_plan['host_schema']).items():
        same(answer[key], value, 'wrong selected role context ' + key)
    same(sorted(answer['functions']), ['compare_names', 'host_names_equal'], 'wrong selected context closure')
    params = [[name, kind, 'view'] if type(kind) is dict else [name, kind] for name, kind in wrapper['api']['parameters']]
    source = frozen(SOURCE); start = source.index('{', source.index('pub compare_names(')); stop = source.index('}', start) + 1
    for name in ('compare_names', 'host_names_equal'):
        fn = answer['functions'][name]; same(fn['parameters'], params, 'changed context roles'); same(fn['result'], 'BitRead', 'changed context result')
        same(fn['body'], source[start:stop] if name == 'compare_names' else 'Core binding', 'changed selected body')
    same(answer['functions']['compare_names']['calls'], ['host_names_equal'], 'changed wrapper call')


def check_snapshot(snapshot, old_plan, item=None, artifact=None):
    if item is None: return a.check_snapshot(snapshot, old_plan)
    entry = '$RUN_ROOT/' + item['core_relative']
    require(type(snapshot['version']) is int and snapshot['version'] == 1, 'invalid snapshot version')
    same(snapshot['entry'], entry, 'wrong checked entry')
    same(snapshot['sources'], [[entry, artifact['core']], *a.base.source_closure()], 'wrong resolved source closure')
    a.check_declaration(snapshot['interface'], item, old_plan)
    mutate_core(artifact['core'], ['condition', 'field', 'segment'])  # Shape check only; do not use its result.


def obligations(data, plan, wrapper_plan, old_plan):
    tools = data['tools']; source = '$VIVE_ROOT/' + SOURCE; provider = '$VIVE_ROOT/' + PROVIDER
    options = ['--core-library', provider, '--core-query', 'compiled', '--lake', tools['lake']]
    result = []
    def add(label, argv, kind, cwd='$VIVE_ROOT', **facts):
        argv = interface_command(argv, native=data.get('native_backend') == 'c')
        result.append(dict(label=label, argv=argv, kind=kind, cwd=cwd, **facts))
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'lean', '$VIVE_ROOT/core')
    add('rustc-version', [tools['rustc'], '-vV'], 'rust-version')
    add('rustc-target-cfg', [tools['rustc'], '--print', 'cfg', '--target', tools['target']], 'rust-cfg')
    add('provider-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit')
    add('provider-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider')
    add('source-check', [tools['python'], '$VIVE_ROOT/surface/vive', 'check', source, *options], 'check')
    add('source-api', [tools['python'], '$VIVE_ROOT/surface/vive', 'api', source, '--entry', 'compare_names', *options], 'api')
    add('source-context', [tools['python'], '$VIVE_ROOT/surface/tools/context.py', source, '--entry', 'compare_names', '--format', 'structured', *options], 'context')
    for item in units(plan, wrapper_plan):
        identity = item['id']; directory = '$RUN_ROOT/' + identity; generated = '$RUN_ROOT/' + item['core_relative']
        if item['cohort'] == 'correct':
            add(identity + '-emit', [tools['python'], '$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', 'compare_names',
                '--calls', item['style'], '--export-name', 'surface_export', '--output', generated, '--map', directory + '/source-map.json', *options], 'emit', unit=item)
        add(identity + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', generated], 'admit', unit=item)
        add(identity + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', generated], 'snapshot', unit=item)
        add(identity + '-reference', [tools['lake'], 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', generated, directory + '/inputs.json'], 'reference', '$VIVE_ROOT/core', unit=item)
        add(identity + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', generated, 'surface_export'], 'export', '$VIVE_ROOT/core', unit=item)
        for mode in (('O0', 'O3') if item['cohort'] == 'correct' else ('O3',)):
            binary = directory + '/' + mode + '.bin'
            add(identity + '-' + mode + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'], *a.rt.MODES[mode], '-Dwarnings', directory + '/observer.rs', '-o', binary], 'build', unit=item)
            for i, row in enumerate(item['rows']): add(identity + '-' + mode + '-' + row['id'], [binary, str(i)], 'native', unit=item, row=row)
    add('provider-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider')
    require(len(result) == 107, 'changed role actor program')
    return result


def git_obligations(data):
    rev, build = data['source_revision'], data['core_tools_built_from']
    head = (['rev-parse', 'HEAD'], rev + '\n'); status = (['status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS], '')
    result = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
              (['diff', build, rev, '--', 'core'], ''), (['check-ignore', data['artifacts_relative']], data['artifacts_relative'] + '\n')]
    result.extend((['rev-parse', rev + ':' + path], data['source_objects'][path] + '\n') for path in DEPENDENCIES)
    result.extend((['show', freeze + ':' + path], frozen(path)) for path, freeze in FREEZES.items())
    for _ in range(107): result.extend([head, status, head, status])
    return [*result, head, status]


def validate_report(data, plan, wrapper_plan, old_plan):
    try: return _validate(data, plan, wrapper_plan, old_plan)
    except (KeyError, TypeError, IndexError, StopIteration, RuntimeError) as error:
        raise ValueError('malformed role receipt: ' + str(error)) from error


def _validate(data, plan, wrapper_plan, old_plan):
    same(data['status'], PASSED, 'incomplete role gate'); same(data['coverage'], COUNTS, 'wrong separately scored counts')
    for supplied, path in ((plan, PLAN), (wrapper_plan, a.PLAN), (old_plan, OLD_PLAN)): same(supplied, decode(frozen(path)), 'changed frozen role contract')
    same(data['contracts'], dict(plan=plan, wrapper_plan=wrapper_plan, source_plan=old_plan), 'changed retained contracts')
    same(data['freezes'], [dict(path=p, revision=r) for p, r in FREEZES.items()], 'changed freezes')
    same(data['environment'], dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'), 'unqualified environment')
    same(data['initializers_before'], [dict(path=p, present=False) for p in INITIALIZERS], 'unreviewed initializer')
    same(data['initializers_after'], data['initializers_before'], 'initializer appeared')
    require(all(data[k] is True for k in ('source_execution', 'reference_execution', 'native_execution', 'artifacts_verified')), 'incomplete execution')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(data[key]) is str and re.fullmatch('[0-9a-f]{40}', data[key]) is not None, 'nonimmutable source/tool pin')
        same(a.rt.git_read('rev-parse', '--verify', data[key] + '^{commit}').strip(), data[key], 'unknown source/tool pin')
    same(a.rt.git_read('diff', data['core_tools_built_from'], data['source_revision'], '--', 'core'), '', 'Core differs from actual build')
    relative = data['artifacts_relative']; path = Path(relative)
    require(type(relative) is str and not path.is_absolute() and path.as_posix() == relative and len(path.parts) > 1 and path.parts[0] == '.local' and '..' not in path.parts, 'invalid artifact root')
    same(sorted(data['source_objects']), sorted(DEPENDENCIES), 'wrong dependency set')
    for p in DEPENDENCIES: same(a.rt.git_read('rev-parse', data['source_revision'] + ':' + p).strip(), data['source_objects'][p], 'wrong dependency object')
    protected = data['protection']; same(sorted(protected), sorted([SOURCE, PROVIDER, HOST]), 'wrong protected source set')
    for p, state in protected.items():
        same({k: state[k] for k in ('kind', 'canonical', 'text')}, dict(kind='regular-file', canonical='$VIVE_ROOT/' + p, text=frozen(p)), 'wrong protected source')
        require(type(state['mode']) is str and re.fullmatch('[0-7]{4}', state['mode']) is not None, 'missing protected mode')
    tools = data['tools']; require(set(tools) == {'python', 'lake', 'rustc', 'target'} and all(type(v) is str and v for v in tools.values()), 'missing tool identities')
    require(re.fullmatch('[A-Za-z0-9_.-]+', tools['target']) is not None, 'invalid Rust target')
    specs = obligations(data, plan, wrapper_plan, old_plan); records = unique(data['commands'], lambda r: r['label'], 'role command')
    same(list(records), [s['label'] for s in specs], 'missing/extra/misordered actors')
    artifacts = unique(data['artifacts'], lambda r: r['id'], 'role artifact'); all_units = units(plan, wrapper_plan)
    same(list(artifacts), [u['id'] for u in all_units], 'wrong correct/mutant artifacts')
    for item in all_units:
        artifact = artifacts[item['id']]
        if item['cohort'] == 'mutant':
            parent = artifacts[item['parent']]; text, edit = mutate_core(parent['core'], item['mutation']['argument_order'])
            same(artifact['core'], text, 'mutation changed more than one scalar routing')
            same(artifact['mutation'], dict(parent=item['parent'], **edit), 'wrong mutation localization')
            same(artifact['snapshot']['interface'], parent['snapshot']['interface'], 'mutation changed full checked ABI')
    for spec in specs:
        row = records[spec['label']]
        require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed actor cannot qualify')
        require(type(row.get('stdout')) is str and type(row.get('stderr')) is str and not row['stderr'], 'lost actor streams')
        same(row['argv'], spec['argv'], 'wrong argv'); same(row['cwd'], spec['cwd'], 'wrong cwd')
        same(row['protected_before'], protected, 'source changed before actor'); same(row['protected_after'], protected, 'source changed after actor')
        text, kind = row['stdout'], spec['kind']; item = spec.get('unit'); artifact = artifacts[item['id']] if item else None
        if kind == 'lean': require(text.startswith('Lean (version '), 'missing Lean identity')
        elif kind == 'rust-version': require('host: ' + tools['target'] in text.splitlines(), 'wrong Rust host')
        elif kind == 'rust-cfg': require('target_pointer_width="64"' in text.splitlines(), '64-bit target required')
        elif kind == 'admit': require(text.startswith('checked '), 'missing actual Core admission')
        elif kind == 'provider': check_snapshot(decode(text), old_plan)
        elif kind == 'check': same(decode(text), dict(status='checked', profile='scalar-0-readonly-host', functions=12, core_admission='not-run'), 'wrong Source check')
        elif kind == 'api': same(decode(text), a.expected_api(wrapper_plan, old_plan, 'compare_names'), 'wrong API/fingerprint')
        elif kind == 'context': check_context(decode(text), wrapper_plan, old_plan, data['source_objects'][SOURCE])
        elif kind == 'emit':
            same(text, '', 'emission used stdout'); require(artifact['map']['source'] == 'accessor-wrappers.vive' and artifact['map']['mappings'], 'missing original Source map')
        elif kind == 'snapshot': same(decode(text), artifact['snapshot'], 'raw snapshot differs'); check_snapshot(artifact['snapshot'], old_plan, item, artifact)
        elif kind == 'reference':
            same(artifact['inputs'], a.reference_inputs(item), 'changed input-only tape')
            same(decode(text), reference_expected(item, plan), 'wrong frozen Reference answers'); same(artifact['reference'], decode(text), 'raw Reference differs')
        elif kind == 'export':
            require(text.strip(), 'empty Rust export'); same(artifact['rust'], text, 'raw Rust differs')
            same(artifact['observer'], a.observer.render_observer(item['wrapper'], item['rows']), 'changed input-only observer')
        elif kind == 'build': same(text, '', 'build used stdout')
        elif kind == 'native': same(decode(text), native_expected(item, spec['row'], plan), 'wrong literal native output')
    same(decode(records['provider-before']['stdout']), decode(records['provider-after']['stdout']), 'provider changed')
    guards = git_obligations(data); require(len(data['git_commands']) == len(guards), 'missing Git guards')
    for i, (row, (argv, stdout)) in enumerate(zip(data['git_commands'], guards)):
        require(row['label'] == 'git-' + str(i) and type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed/misordered guard')
        same(row['argv'], ['git', *argv], 'wrong guard argv'); same(row['cwd'], '$VIVE_ROOT', 'wrong guard cwd')
        same(row['stdout'], stdout, 'wrong guard output'); same(row['stderr'], '', 'lost Git stderr')
    same([r['path'] for r in data['cleanup']], [s['argv'][-1] for s in specs if s['kind'] == 'build'], 'wrong cleanup coverage')
    for row in data['cleanup']: require(row['removed'] is True and row['active_consumers'] == [] and type(row['recovered_allocated_bytes']) is int and row['recovered_allocated_bytes'] >= 0, 'incomplete/unsafe cleanup')
    same(data['recovered_allocated_bytes'], sum(r['recovered_allocated_bytes'] for r in data['cleanup']), 'wrong recovered bytes')
    return deepcopy(COUNTS)
