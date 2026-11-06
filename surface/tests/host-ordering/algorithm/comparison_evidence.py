"""Frozen Core A behavior and receipt obligations, not a cost comparison.

Answers remain the original 36 and controlled 14 literals. The native observer
constructs inputs only; the checked Core entry is explicit rather than inferred.
"""
from copy import deepcopy
from functools import lru_cache
from importlib import import_module
import posixpath
import re

c = import_module('surface.tests.host-ordering.algorithm.controlled_evidence')
base, rt = c.base, c.rt
require, same, decode, unique = c.require, c.same, c.decode, c.unique
ROOT, CORE, BASE = c.ROOT, c.CORE, c.BASE
PLAN, CONTROL = BASE + 'comparison-plan.json', BASE + 'core-accessor-control.vive'
PROVIDER, HOST, OLD, BEHAVIOR = c.PROVIDER, c.HOST, c.OLD_PLAN, c.BEHAVIOR
FREEZES = {PLAN: '762f20aafe6bc8f9c7e39c699b4698732a23ef36',
           CONTROL: '7f190c8f6694c46f9f2cbb379a006c71e2e168bb', **c.FREEZES}
DEPENDENCIES = tuple(dict.fromkeys((*c.DEPENDENCIES, *FREEZES,
    BASE + 'comparison_evidence.py', BASE + 'run_comparison.py')))
INITIALIZERS = c.INITIALIZERS
COUNTS = dict(commands=253, core_units=15, original_histories=36, controlled_histories=14,
    provider_admissions=30, provider_snapshots=30, core_admissions=15, unit_snapshots=15,
    Reference_observations=50, rust_exports=15, rust_builds=30, native_observations=100)
PASSED = 'passed-Core-A-original36-controlled14'
ORIGINALS = (CONTROL, PROVIDER, HOST, c.SOURCE, c.WRAPPERS)


from surface.tests.cross_layer.native_commands import interface_command

@lru_cache(maxsize=12)
def frozen(path):
    require(path in FREEZES, 'unreviewed comparison input')
    return rt.git_read('show', FREEZES[path] + ':' + path)


def contracts(): return [decode(frozen(p)) for p in (PLAN, c.PLAN, OLD, BEHAVIOR)]


def units(controlled, behavior):
    original = base.units(decode(frozen(base.PLAN)), behavior)[0]
    result = [dict(**original, cohort='algorithm', entry='core_ordering', history=None)]
    result[0]['id'] = 'original'
    for item in c.units(controlled, behavior)[::2]:
        value = deepcopy(item); value.pop('style'); value['id'] = item['history']
        value['entry'] = 'core_order_count' if item['cohort'] == 'count_wrapper' else 'core_ordering'
        result.append(value)
    require(len(result) == 15 and sum(len(u['rows']) for u in result) == 50, 'wrong comparison cohort')
    return result


def fixture(item, controlled, relative):
    c.artifact_relative(relative)
    if item['history'] is not None:
        return c.provider_fixture(c.histories(controlled)[item['history']], relative)
    original = frozen(PROVIDER); before = 'import ../../../../core/bench/defradb-ordering/host.vive\n'
    require(original.count(before) == 1, 'changed original provider import')
    target = posixpath.relpath(HOST, relative + '/original')
    same(posixpath.normpath(posixpath.join(relative, 'original', target)), HOST, 'original import retargeted')
    return dict(id='original', path='$RUN_ROOT/original/provider.vive', text=original.replace(before, 'import ' + target + '\n', 1),
        mutation=None, original_import=before.strip(), relative_import='import ' + target, target='$VIVE_ROOT/' + HOST)


def control_path(item): return '$RUN_ROOT/' + item['id'] + '/control.vive'


def reference_inputs(item):
    rows = c.reference_inputs(item)
    for row in rows: row['procedure'] = item['entry']
    return rows


def reference_expected(item, controlled, behavior):
    return base.reference_expected(behavior) if item['history'] is None else c.reference_expected(item, controlled)


def native_expected(item, row, controlled, behavior):
    if item['history'] is not None: return c.native_expected(row, controlled)
    return base.native_expected(next(r for r in behavior['cases'] if r['id'] == row['id']))


def render_observer(item): return c.render_observer(item)


def check_control(interface, plan, old):
    procedures = unique(interface['procedures'], lambda r: r['name'], 'Core control declaration')
    boundary = plan['control_A']; names = [boundary['policy_entry'], boundary['wrapper_entry']]
    same(names, ['core_ordering', 'core_order_count'], 'changed authored entries')
    for name, inputs in zip(names, [boundary['policy_inputs'], boundary['wrapper_inputs']]):
        proc = procedures[name]; same([proc[k] for k in ('params', 'keyParams', 'orderParams')], [[], [], []], 'generic Core control')
        fs = proc['formals']; same([f['name'] for f in fs], [i['name'] for i in inputs] + ['tag', 'payload'], 'wrong ordered control names')
        wanted = [dict(ty={'kind': 'host-record', 'name': i['type'].split('.')[1]}, entry=True, ok=True, err=True) for i in inputs]
        wanted += [dict(ty={'kind': 'word'}, entry=False, ok=True, err=False)] * 2
        same([{k: f[k] for k in ('ty', 'entry', 'ok', 'err')} for f in fs], wanted, 'wrong exact control carrier/masks')
        require(all(f.get('valueInput') is True for f in fs[:len(inputs)]), 'control host lost retained val')
        require(all(f.get('valueInput', False) is False for f in fs[len(inputs):]), 'fresh output became val input')
        require(all(f.get(k) is None for f in fs for k in ('loanFrom', 'loanFromAny', 'pairedFrom')), 'control has returned origin/loan')
    rest = deepcopy(interface); rest['procedures'] = [p for p in interface['procedures'] if p['name'] not in names]
    base.check_provider(rest, old)
    same(sorted(n['name'] for n in interface['nominals']), sorted(n['name'] for n in old['host_schema']), 'wrong complete host schema set')


def check_snapshot(value, plan, old, provider, item=None):
    require(type(value['version']) is int and value['version'] == 1, 'wrong snapshot version')
    entry = provider['path']; sources = [[entry, provider['text']], ['$VIVE_ROOT/' + HOST, frozen(HOST)]]
    if item is None: base.check_provider(value['interface'], old)
    else:
        entry = control_path(item); sources = [[entry, frozen(CONTROL)], *sources]
        check_control(value['interface'], plan, old)
    same(sorted(n['name'] for n in value['interface']['nominals']), sorted(n['name'] for n in old['host_schema']), 'wrong complete provider schema set')
    same(value['entry'], entry, 'wrong checked entry'); same(value['sources'], sources, 'changed exact ordered control/provider/host closure')


def obligations(data, controlled, behavior):
    tools = data['tools']; result = []
    def add(label, argv, kind, cwd='$VIVE_ROOT', **facts):
        argv = interface_command(argv, native=data.get('native_backend') == 'c')
        result.append(dict(label=label, argv=argv, kind=kind, cwd=cwd, **facts))
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'lean', '$VIVE_ROOT/core')
    add('rustc-version', [tools['rustc'], '-vV'], 'rust-version')
    add('rustc-target-cfg', [tools['rustc'], '--print', 'cfg', '--target', tools['target']], 'rust-cfg')
    for item in units(controlled, behavior):
        name = item['id']; directory = '$RUN_ROOT/' + name; provider = directory + '/provider.vive'; control = control_path(item)
        add(name + '-provider-admit-before', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit', unit=item)
        add(name + '-provider-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider', unit=item)
        add(name + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', control], 'admit', unit=item)
        add(name + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', control], 'snapshot', unit=item)
        add(name + '-reference', [tools['lake'], 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', control, directory + '/inputs.json'], 'reference', '$VIVE_ROOT/core', unit=item)
        add(name + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', control, item['entry']], 'export', '$VIVE_ROOT/core', unit=item)
        for mode, flags in rt.MODES.items():
            binary = directory + '/' + mode + '.bin'
            add(name + '-' + mode + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'], *flags, '-Dwarnings', directory + '/observer.rs', '-o', binary], 'build', unit=item)
            for index, row in enumerate(item['rows']):
                add(name + '-' + mode + '-' + row['id'], [binary, str(index)], 'native', unit=item, row=row,
                    retire_after=index == len(item['rows']) - 1)
        add(name + '-provider-admit-after', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit', unit=item)
        add(name + '-provider-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider', unit=item)
    require(len(result) == COUNTS['commands'], 'changed Core comparison actor program')
    return result


def check_output(spec, row, data, plan, controlled, old, behavior, providers, artifacts):
    require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed actor cannot qualify')
    require(type(row.get('stdout')) is str and type(row.get('stderr')) is str and not row['stderr'], 'lost/unexpected streams')
    text, kind = row['stdout'], spec['kind']; item = spec.get('unit'); artifact = artifacts[item['id']] if item else None
    if kind == 'lean': require(text.startswith('Lean (version '), 'missing Lean identity')
    elif kind == 'rust-version':
        require(text.startswith('rustc '), 'missing Rust compiler identity')
        hosts = [s.removeprefix('host: ') for s in text.splitlines() if s.startswith('host: ')]
        same(hosts, [data['tools']['target']], 'wrong or ambiguous Rust host')
    elif kind == 'rust-cfg':
        same([s for s in text.splitlines() if s.startswith('target_pointer_width=')], ['target_pointer_width="64"'], '64-bit target required')
    elif kind == 'admit': require(text.startswith('checked '), 'missing actual Core admission')
    elif kind == 'provider': check_snapshot(decode(text), plan, old, providers[item['id']])
    elif kind == 'snapshot':
        same(decode(text), artifact['snapshot'], 'raw Core snapshot differs'); check_snapshot(artifact['snapshot'], plan, old, providers[item['id']], item)
    elif kind == 'reference':
        same(artifact['inputs'], reference_inputs(item), 'wrong selected Core procedure/inputs')
        same(decode(text), reference_expected(item, controlled, behavior), 'wrong frozen Reference answers')
        same(artifact['reference'], decode(text), 'Reference summary differs from raw')
    elif kind == 'export': require(text.strip(), 'empty Rust export'); same(artifact['rust'], text, 'raw Rust differs')
    elif kind == 'build': same(text, '', 'Rust build used stdout')
    elif kind == 'native': same(decode(text), native_expected(item, spec['row'], controlled, behavior), 'wrong literal native result/input/allocation')


def git_obligations(data):
    revision, build = data['source_revision'], data['core_tools_built_from']
    head = (['rev-parse', 'HEAD'], revision + '\n'); status = (['status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS], '')
    result = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
        (['diff', build, revision, '--', 'core'], ''), (['check-ignore', data['artifacts_relative']], data['artifacts_relative'] + '\n')]
    result += [(['rev-parse', revision + ':' + p], data['source_objects'][p] + '\n') for p in DEPENDENCIES]
    result += [(['show', rev + ':' + p], frozen(p)) for p, rev in FREEZES.items()]
    for _ in range(COUNTS['commands']): result += [head, status, head, status]
    return [*result, head, status]


def validate_report(data, plan, controlled, old, behavior):
    try: return _validate(data, plan, controlled, old, behavior)
    except (KeyError, TypeError, IndexError, StopIteration, RuntimeError) as error:
        raise ValueError('malformed Core comparison receipt: ' + str(error)) from error


def _validate(data, plan, controlled, old, behavior):
    same(data['status'], PASSED, 'incomplete Core A gate'); same(data['coverage'], COUNTS, 'wrong comparison coverage')
    for value, path in ((plan, PLAN), (controlled, c.PLAN), (old, OLD), (behavior, BEHAVIOR)):
        same(value, decode(frozen(path)), 'changed frozen contract')
    same(data['contracts'], dict(plan=plan, controlled=controlled, source_plan=old, behavior=behavior), 'wrong retained contracts')
    same(data['freezes'], [dict(path=p, revision=r) for p, r in FREEZES.items()], 'wrong frozen pins')
    same(data['environment'], dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'), 'unqualified environment')
    require(data['source_compilation'] is False and data['source_execution'] is False and data['reference_execution'] is True and
            data['native_execution'] is True and data['artifacts_verified'] is True, 'wrong execution scope')
    same(data['initializers_before'], [dict(path=p, present=False) for p in INITIALIZERS], 'unreviewed initializer')
    same(data['initializers_after'], data['initializers_before'], 'initializer appeared')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(data[key]) is str and re.fullmatch('[0-9a-f]{40}', data[key]) is not None, 'nonimmutable tool/source pin')
        same(rt.git_read('rev-parse', '--verify', data[key] + '^{commit}').strip(), data[key], 'unknown source/tool pin')
    same(rt.git_read('diff', data['core_tools_built_from'], data['source_revision'], '--', 'core'), '', 'Core differs from actual build')
    c.artifact_relative(data['artifacts_relative']); same(sorted(data['source_objects']), sorted(DEPENDENCIES), 'wrong dependencies')
    for path in DEPENDENCIES: same(rt.git_read('rev-parse', data['source_revision'] + ':' + path).strip(), data['source_objects'][path], 'wrong dependency object')
    selected = units(controlled, behavior); providers = unique(data['fixtures'], lambda r: r['id'], 'provider fixture')
    same(list(providers), [u['id'] for u in selected], 'wrong fixture cohort/order')
    for item in selected: same(providers[item['id']], fixture(item, controlled, data['artifacts_relative']), 'changed provider substitution/import')
    protection = data['protection']; expected = {p: ('$VIVE_ROOT/' + p, frozen(p)) for p in ORIGINALS}
    for item in selected:
        provider = providers[item['id']]; expected[provider['path']] = (provider['path'], provider['text'])
        expected[control_path(item)] = (control_path(item), frozen(CONTROL))
    same(sorted(protection), sorted(expected), 'wrong protected source/provider/control paths')
    for path, (canonical, text) in expected.items():
        state = protection[path]
        same({k: state[k] for k in ('kind', 'canonical', 'text')}, dict(kind='regular-file', canonical=canonical, text=text), 'changed protected source bytes/kind')
        require(type(state['mode']) is str and re.fullmatch('[0-7]{4}', state['mode']) is not None, 'invalid protected mode')
    tools = data['tools']; require(set(tools) == {'lake', 'rustc', 'target'} and all(type(v) is str and v for v in tools.values()), 'missing tool paths')
    require(re.fullmatch('[A-Za-z0-9_.-]+', tools['target']) is not None, 'unsafe Rust target')
    artifacts = unique(data['artifacts'], lambda r: r['id'], 'control artifact'); same(list(artifacts), [u['id'] for u in selected], 'wrong artifact cohort/order')
    for item in selected:
        a = artifacts[item['id']]; same(a['core'], frozen(CONTROL), 'control was not the exact authored file')
        same(a['inputs'], reference_inputs(item), 'changed Reference tape')
        same(a['observer'], render_observer(item), 'changed input-only observer')
    specs = obligations(data, controlled, behavior); records = unique(data['commands'], lambda r: r['label'], 'comparison actor')
    same(list(records), [s['label'] for s in specs], 'missing/duplicate/misordered actor')
    for spec in specs:
        row = records[spec['label']]; same(row['argv'], spec['argv'], 'wrong actor argv'); same(row['cwd'], spec['cwd'], 'wrong actor cwd')
        same(row['protected_before'], protection, 'source changed before actor'); same(row['protected_after'], protection, 'source changed after actor')
        check_output(spec, row, data, plan, controlled, old, behavior, providers, artifacts)
    for item in selected:
        name = item['id']; same(decode(records[name + '-provider-before']['stdout']), decode(records[name + '-provider-after']['stdout']), 'provider metadata changed')
    guards = git_obligations(data); require(len(data['git_commands']) == len(guards), 'missing source guards')
    for i, (row, (argv, stdout)) in enumerate(zip(data['git_commands'], guards)):
        require(row['label'] == 'git-' + str(i) and type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed/misordered guard')
        same(row['argv'], ['git', *argv], 'wrong guard argv'); same(row['cwd'], '$VIVE_ROOT', 'wrong guard cwd')
        same(row['stdout'], stdout, 'wrong guard output'); same(row['stderr'], '', 'unexpected guard stderr')
    same([r['path'] for r in data['cleanup']], [s['argv'][-1] for s in specs if s['kind'] == 'build'], 'missing/extra cleanup')
    for row in data['cleanup']:
        require(row['removed'] is True and row['active_consumers'] == [] and type(row['recovered_allocated_bytes']) is int and row['recovered_allocated_bytes'] >= 0, 'unsafe/incomplete owned cleanup')
    same(data['recovered_allocated_bytes'], sum(r['recovered_allocated_bytes'] for r in data['cleanup']), 'wrong cleanup bytes')
    return deepcopy(COUNTS)
