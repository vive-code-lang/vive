"""Literal, ABI and retained-evidence checks for the first ordering cohort.

Only the 36 earlier stable ordering inputs are included. The accessor, controlled
provider, ordinary-error and misuse packets remain separate and unrun. Imported
historical ordering_host metadata is allowed; no new body may delegate to it.
"""
from copy import deepcopy
from functools import lru_cache
import hashlib
from importlib import import_module
import json
from pathlib import Path
import re

rt = import_module('surface.tests.host-ordering.run_source_runtime')
require, same, decode, unique = rt.require, rt.same, rt.decode, rt.unique
ROOT, CORE = rt.ROOT, rt.CORE
BASE = 'surface/tests/host-ordering/algorithm/'
PLAN, SOURCE, PROVIDER = BASE + 'plan.json', BASE + 'source.vive', BASE + 'provider.vive'
OLD_PLAN = 'surface/tests/host-ordering/source-plan.json'
BEHAVIOR = 'surface/tests/host-ordering/behavior.json'
HOST = 'core/bench/defradb-ordering/host.vive'
FREEZES = {PLAN: '9910aa9791f86adaaf333be6a3b71f49dc1c7ea0',
           SOURCE: '871d511da16cdbb4324d32387585447828d2b322',
           PROVIDER: 'c642f77a8de9e3138e9112d0a645eae759f83959',
           OLD_PLAN: rt.SOURCE_FREEZE, BEHAVIOR: rt.FREEZES[BEHAVIOR], HOST: rt.SOURCE_FREEZE}
DEPENDENCIES = ('core', 'surface/compiler', 'surface/tools', 'surface/vive',
    'surface/tests/cross_layer/processes.py', PLAN, SOURCE, PROVIDER, OLD_PLAN, BEHAVIOR,
    'surface/tests/host-ordering/check_core.py', 'surface/tests/host-ordering/evidence.py',
    'surface/tests/host-ordering/run_native.py', 'surface/tests/host-ordering/run_source_runtime.py',
    'surface/tests/host-ordering/HostReference.lean', BASE + 'evidence.py', BASE + 'run_algorithm.py')
INITIALIZERS = ('surface/__init__.py', 'surface/tests/__init__.py', 'surface/tests/host-ordering/__init__.py',
                BASE + '__init__.py', 'surface/tests/cross_layer/__init__.py', 'surface/tools/__init__.py')
SIGNATURES = {
    'host_order_count': [('order', 'Order')],
    'host_index_count': [('index', 'Index')],
    'host_order_path_length': [('order', 'Order'), ('condition', 'word')],
    'host_names_equal': [('order', 'Order'), ('index', 'Index'), ('condition', 'word'), ('segment', 'word'), ('field', 'word')],
    'host_order_desc': [('order', 'Order'), ('condition', 'word')],
    'host_index_desc': [('index', 'Index'), ('field', 'word')],
}
RESULTS = {name: 'CountRead' if name in ('host_order_count', 'host_index_count', 'host_order_path_length') else 'BitRead' for name in SIGNATURES}
COUNTS = dict(commands=167, source_programs=1, source_checks=1, source_apis=1, contexts=1,
              provider_admissions=1, provider_snapshots=2, core_units=2, core_admissions=2,
              unit_snapshots=2, Reference_observations=72, rust_exports=2, rust_builds=4, native_observations=144)
PASSED = 'passed-first36-Source-owned-ordering-cohort'


from surface.tests.cross_layer.native_commands import interface_command

@lru_cache(maxsize=6)
def frozen(path):
    require(path in FREEZES, 'unreviewed ordering input')
    return rt.git_read('show', FREEZES[path] + ':' + path)


def contracts():
    return [decode(frozen(path)) for path in (PLAN, OLD_PLAN, BEHAVIOR)]


def units(plan, behavior):
    rows = behavior['cases']
    same([r['id'] for r in rows], plan['original_behavior']['ids'], 'changed original ordering cohort/order')
    require(len(rows) == 36 and len({r['id'] for r in rows}) == 36, 'wrong ordering history count')
    require(all(r['expected']['ok'] is True and type(r['expected']['code']) is int and r['expected']['code'] in (0, 1, 2) for r in rows),
            'ordering codes must be earlier ordinary success literals')
    return [dict(id=style, case='source-owned-ordering', module='host_algorithm', domain='Code', domain_high=2,
                 input_records=['Order', 'Index'], input_names=['order', 'index'], result='Reply', outputs=2,
                 rows=[dict(id=r['id'], order=r['order'], index=r['index']) for r in rows]) for style in ('inline', 'shared')]


def expected_api(old_plan):
    shape = units(decode(frozen(PLAN)), decode(frozen(BEHAVIOR)))[0]
    return rt.expected_api(shape, old_plan)


def reference_expected(behavior):
    result = []
    for row in behavior['cases']:
        inputs = [rt.transport.host_order(row['order']), rt.transport.host_index(row['index'])]
        result.append(dict(id=row['id'], ok=True, words=[1, row['expected']['code']], fault=None, allocations=0,
                           owners_created=0, owners_released=[], elements_held=0, byte_regions=rt.transport.text_regions(inputs)))
    return result


def native_expected(row):
    return dict(ok=True, words=[1, row['expected']['code']], allocations=dict(alloc=0, alloc_zeroed=0, realloc=0, dealloc=0), unchanged_input=True)


def audit_bodies(source, provider, generated=None):
    require(re.search(r'\bordering_host\s*\(', source) is None, 'Source delegates to the historical policy')
    require(re.search(r'^\s*call\s+', provider, re.M) is None, 'new accessors must remain direct projections, not calls')
    same(re.findall(r'^proc (\w+) in ', provider, re.M), list(SIGNATURES), 'changed new accessor bodies')
    if generated is not None:
        local = set(re.findall(r'^(?:private )?proc (\S+) in ', generated, re.M))
        require('surface_export' in local and 'ordering_host' not in local, 'generated Source must own its entry policy')
        calls = re.findall(r'^\s*call\s+(\S+)', generated, re.M)
        require(set(calls) <= local | set(SIGNATURES), 'generated call delegates outside the authored algorithm/accessors')
        require('ordering_host' not in calls, 'generated call delegates to historical ordering')


def check_provider(interface, old_plan):
    rt.check_schema(interface, old_plan)
    procedures = unique(interface['procedures'], lambda row: row['name'], 'provider declaration')
    same(sorted(procedures), sorted([*SIGNATURES, 'ordering_host']), 'unexpected provider declaration set')
    for name, inputs in SIGNATURES.items():
        procedure = procedures[name]
        same([procedure[k] for k in ('params', 'keyParams', 'orderParams')], [[], [], []], 'generic accessor is unsupported')
        formals = procedure['formals']
        same([f['name'] for f in formals], [n for n, _ in inputs] + ['result'], 'accessor formal names/order changed')
        expected = [dict(ty={'kind': 'word'} if ty == 'word' else {'kind': 'host-record', 'name': ty}, entry=True, ok=True, err=True)
                    for _, ty in inputs] + [dict(ty={'kind': 'word'}, entry=False, ok=True, err=False)]
        same([{k: f[k] for k in ('ty', 'entry', 'ok', 'err')} for f in formals], expected, 'accessor kind/masks changed')
        require(all(f.get('valueInput') is True for f in formals[:-1]), 'accessor inputs must be retained val values')
        require(all(f.get(k) is None for f in formals for k in ('loanFrom', 'loanFromAny', 'pairedFrom')), 'accessor returns a loan')


def source_closure():
    return [['$VIVE_ROOT/' + PROVIDER, frozen(PROVIDER)], ['$VIVE_ROOT/' + HOST, frozen(HOST)]]


def check_snapshot(snapshot, old_plan, item=None, artifact=None):
    require(type(snapshot['version']) is int and snapshot['version'] == 1, 'wrong checked snapshot version')
    entry, sources = '$VIVE_ROOT/' + PROVIDER, source_closure()
    if item is not None:
        entry = '$RUN_ROOT/' + item['id'] + '/generated.vive'
        sources = [[entry, artifact['core']], *sources]
        rt.check_declaration(snapshot['interface'], item, old_plan)
        audit_bodies(frozen(SOURCE), frozen(PROVIDER), artifact['core'])
    else: check_provider(snapshot['interface'], old_plan)
    same(snapshot['entry'], entry, 'wrong checked entry')
    same(snapshot['sources'], sources, 'wrong ordered Core closure or implementation bytes')


def obligations(data, plan, old_plan, behavior):
    tools = data['tools']; provider = '$VIVE_ROOT/' + PROVIDER; source = '$VIVE_ROOT/' + SOURCE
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
    add('source-api', [tools['python'], '$VIVE_ROOT/surface/vive', 'api', source, '--entry', 'run', *options], 'api')
    add('source-context', [tools['python'], '$VIVE_ROOT/surface/tools/context.py', source, '--entry', 'run', '--format', 'structured', *options], 'context')
    for item in units(plan, behavior):
        style = item['id']; directory = '$RUN_ROOT/' + style; generated = directory + '/generated.vive'
        add(style + '-emit', [tools['python'], '$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', 'run', '--calls', style,
                            '--export-name', 'surface_export', '--output', generated, '--map', directory + '/source-map.json', *options], 'emit', unit=item)
        add(style + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', generated], 'admit', unit=item)
        add(style + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', generated], 'snapshot', unit=item)
        add(style + '-reference', [tools['lake'], 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean',
                                 generated, directory + '/inputs.json'], 'reference', '$VIVE_ROOT/core', unit=item)
        add(style + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', generated, 'surface_export'], 'export', '$VIVE_ROOT/core', unit=item)
        for mode, flags in rt.MODES.items():
            binary = directory + '/' + mode + '.bin'
            add(style + '-' + mode + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'], *flags, '-Dwarnings',
                                              directory + '/observer.rs', '-o', binary], 'build', unit=item)
            for i, row in enumerate(behavior['cases']): add(style + '-' + mode + '-' + row['id'], [binary, str(i)], 'native', unit=item, row=row)
    add('provider-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider')
    require(len(result) == 167, 'changed first-cohort actor count')
    return result


def git_obligations(data):
    rev, build = data['source_revision'], data['core_tools_built_from']
    head = (['rev-parse', 'HEAD'], rev + '\n'); status = (['status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS], '')
    result = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
              (['diff', build, rev, '--', 'core'], ''), (['check-ignore', data['artifacts_relative']], data['artifacts_relative'] + '\n')]
    result.extend((['rev-parse', rev + ':' + path], data['source_objects'][path] + '\n') for path in DEPENDENCIES)
    result.extend((['show', revision + ':' + path], frozen(path)) for path, revision in FREEZES.items())
    for _ in range(167): result.extend([head, status, head, status])
    return [*result, head, status]


def validate_report(data, plan, old_plan, behavior):
    try: return _validate(data, plan, old_plan, behavior)
    except (KeyError, TypeError, IndexError, RuntimeError) as error: raise ValueError('malformed algorithm receipt: ' + str(error)) from error


def _validate(data, plan, old_plan, behavior):
    same(data['status'], PASSED, 'incomplete first ordering cohort')
    for supplied, path in ((plan, PLAN), (old_plan, OLD_PLAN), (behavior, BEHAVIOR)): same(supplied, decode(frozen(path)), 'changed frozen algorithm contract')
    same(data['contracts'], dict(plan=plan, source_plan=old_plan, behavior=behavior), 'changed retained contracts')
    same(data['freezes'], [{'path': path, 'revision': revision} for path, revision in FREEZES.items()], 'changed algorithm freezes')
    same(data['coverage'], COUNTS, 'wrong algorithm coverage')
    same(data['environment'], dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'), 'unqualified algorithm environment')
    same(data['initializers_before'], [dict(path=path, present=False) for path in INITIALIZERS], 'unreviewed Python initializer was present')
    same(data['initializers_after'], data['initializers_before'], 'Python initializer appeared')
    same(data['separate_cohorts'], dict(accessor16='unrun', controlled8='unrun', ordinary_errors6='unrun', misuse='unrun'), 'first cohort overstates separate work')
    require(data['source_execution'] is True and data['reference_execution'] is True and data['native_execution'] is True and
            data['artifacts_verified'] is True, 'incomplete execution/artifact scope')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(data[key]) is str and re.fullmatch('[0-9a-f]{40}', data[key]) is not None, 'non-immutable algorithm pin')
        same(rt.git_read('rev-parse', '--verify', data[key] + '^{commit}').strip(), data[key], 'unknown immutable algorithm pin')
    same(rt.git_read('diff', data['core_tools_built_from'], data['source_revision'], '--', 'core'), '', 'Core differs from actual tool build')
    relative = data['artifacts_relative']; path = Path(relative)
    require(type(relative) is str and not path.is_absolute() and path.as_posix() == relative and len(path.parts) > 1 and
            path.parts[0] == '.local' and '..' not in path.parts, 'invalid isolated algorithm artifacts')
    same(sorted(data['source_objects']), sorted(DEPENDENCIES), 'wrong algorithm dependency set')
    for path in DEPENDENCIES: same(rt.git_read('rev-parse', data['source_revision'] + ':' + path).strip(), data['source_objects'][path], 'wrong algorithm source identity')
    audit_bodies(frozen(SOURCE), frozen(PROVIDER))
    protection = data['protection']
    same(sorted(protection), sorted([SOURCE, PROVIDER, HOST]), 'wrong implementation protection set')
    for path, state in protection.items():
        same({key: state[key] for key in ('kind', 'canonical', 'text')},
             dict(kind='regular-file', canonical='$VIVE_ROOT/' + path, text=frozen(path)), 'protected implementation differs from its pinned blob')
        require(type(state['mode']) is str and re.fullmatch('[0-7]{4}', state['mode']) is not None, 'missing protected mode')
    tools = data['tools']; require(set(tools) == {'python', 'lake', 'rustc', 'target'} and all(type(v) is str and v for v in tools.values()), 'missing algorithm tool identities')
    require(re.fullmatch('[A-Za-z0-9_.-]+', tools['target']) is not None, 'invalid Rust target')
    specs = obligations(data, plan, old_plan, behavior)
    records = unique(data['commands'], lambda row: row['label'], 'algorithm actor')
    same(list(records), [spec['label'] for spec in specs], 'missing/extra/misordered algorithm actors')
    artifacts = unique(data['artifacts'], lambda row: row['id'], 'algorithm unit'); same(list(artifacts), ['inline', 'shared'], 'wrong algorithm units')
    for spec in specs:
        row = records[spec['label']]
        require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed algorithm actor')
        require(type(row.get('stdout')) is str and type(row.get('stderr')) is str and not row['stderr'], 'lost/unexpected actor streams')
        same(row['argv'], spec['argv'], 'wrong algorithm argv'); same(row['cwd'], spec['cwd'], 'wrong algorithm cwd')
        same(row['protected_before'], protection, 'wrong protected implementation before actor')
        same(row['protected_after'], protection, 'actor changed protected Source/provider bytes/modes/kinds')
        text, kind = row['stdout'], spec['kind']; item = spec.get('unit'); artifact = artifacts[item['id']] if item else None
        if kind == 'lean': require(text.startswith('Lean (version '), 'missing Lean identity')
        elif kind == 'rust-version': require('host: ' + tools['target'] in text.splitlines(), 'wrong actual Rust target')
        elif kind == 'rust-cfg': require('target_pointer_width="64"' in text.splitlines(), 'algorithm observer needs 64-bit target')
        elif kind == 'admit': require(text.startswith('checked '), 'missing actual Core admission')
        elif kind == 'provider': check_snapshot(decode(text), old_plan)
        elif kind == 'check': same(decode(text), dict(status='checked', profile='scalar-0-readonly-host', functions=7, core_admission='not-run'), 'wrong checked Source shape')
        elif kind == 'api': same(decode(text), expected_api(old_plan), 'wrong exact public algorithm API/fingerprint')
        elif kind == 'context':
            answer = decode(text); same(answer['profile'], 'scalar-0-readonly-host', 'wrong context profile')
            same(answer['validation'], 'surface-check-passed', 'unchecked algorithm context')
            same(answer['module'], 'host_algorithm', 'wrong context module')
            same(answer['revision'], data['source_objects'][SOURCE], 'wrong Source-only algorithm context revision')
            same(answer['hosts'], old_plan['host_schema'], 'wrong context schema')
            same(answer['domains'], {'Count': [0, 4294967295], 'Code': [0, 2]}, 'context hid a Count/Code guard contract')
            same(answer['sums'], {'CountRead': [['Err', []], ['Ok', ['Count']]], 'BitRead': [['Err', []], ['Ok', ['Bool']]],
                                 'Reply': [['Err', ['Code']], ['Ok', ['Code']]]}, 'context lost nullary read outcomes')
            same(answer['functions']['run']['parameters'], [['order', {'host': 'Order'}, 'view'], ['index', {'host': 'Index'}, 'view']], 'wrong context roots')
            same(answer['functions']['run']['result'], 'Reply', 'wrong context result')
            same(sorted(answer['functions']['run']['calls']), sorted(SIGNATURES), 'context did not expose six read accessors')
            same(sorted(answer['functions']), sorted(['run', *SIGNATURES]), 'context function closure differs')
            for name, inputs in SIGNATURES.items():
                callee = answer['functions'][name]
                parameters = [[formal, 'Count'] if kind == 'word' else [formal, {'host': kind}, 'view'] for formal, kind in inputs]
                same(callee['parameters'], parameters, 'context changed accessor parameter roles')
                same(callee['result'], RESULTS[name], 'context changed accessor named result')
                same(callee['body'], 'Core binding', 'context obscured accessor provider boundary')
            source = frozen(SOURCE); start = source.index('pub run(')
            same(answer['functions']['run']['body'], source[source.index('{', start):source.rfind('}') + 1], 'context returned a different policy body')
            require('ordering_host' not in answer['functions'], 'context delegates historical ordering')
        elif kind == 'emit':
            same(text, '', 'emission unexpectedly used stdout'); require(bool(artifact['core'].strip()) and artifact['map']['source'] == 'source.vive' and artifact['map']['mappings'], 'missing emitted source/map')
        elif kind == 'snapshot': same(decode(text), artifact['snapshot'], 'raw generated snapshot differs'); check_snapshot(artifact['snapshot'], old_plan, item, artifact)
        elif kind == 'reference':
            same(artifact['inputs'], rt.reference_inputs(item), 'changed Reference inputs')
            same(decode(text), reference_expected(behavior), 'wrong original-code Reference answers')
            same(artifact['reference'], decode(text), 'raw Reference summary differs')
        elif kind == 'export':
            require(bool(text.strip()), 'empty Rust export'); same(artifact['rust'], text, 'raw/generated Rust differs')
            same(artifact['observer'], rt.render_observer(item), 'trusted observer changed')
        elif kind == 'build': same(text, '', 'Rust build used stdout')
        elif kind == 'native': same(decode(text), native_expected(spec['row']), 'wrong original-code native answer/input/allocation')
    same(decode(records['provider-before']['stdout']), decode(records['provider-after']['stdout']), 'provider changed during algorithm run')
    expected_guards = git_obligations(data); require(len(data['git_commands']) == len(expected_guards), 'missing algorithm guards')
    for i, (row, (argv, stdout)) in enumerate(zip(data['git_commands'], expected_guards)):
        require(row['label'] == 'git-' + str(i) and type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed/misordered algorithm guard')
        same(row['argv'], ['git', *argv], 'wrong guard argv'); same(row['cwd'], '$VIVE_ROOT', 'wrong guard cwd')
        same(row['stdout'], stdout, 'wrong guard output'); same(row['stderr'], '', 'lost Git stderr')
    builds = [spec['argv'][-1] for spec in specs if spec['kind'] == 'build']
    same([row['path'] for row in data['cleanup']], builds, 'wrong cleanup coverage')
    for row in data['cleanup']: require(row['removed'] is True and row['active_consumers'] == [] and type(row['recovered_allocated_bytes']) is int and row['recovered_allocated_bytes'] >= 0, 'unsafe/incomplete cleanup')
    same(data['recovered_allocated_bytes'], sum(row['recovered_allocated_bytes'] for row in data['cleanup']), 'wrong reclaimed bytes')
    return dict(Source_implementations=1, styles=2, Reference=72, native=144, builds=4, commands=167, separate_cohorts='unrun')
