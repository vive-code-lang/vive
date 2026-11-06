"""Controlled ablation receipts, conditional on a complete matching Main36.

The intentionally false projection providers remain diagnostic fixtures. Literal
answers, input observers and checked-schema helpers are inherited, not calibrated.
"""
from copy import deepcopy
from importlib import import_module
import hashlib
import json
from pathlib import PurePosixPath
import posixpath
import re

main = import_module('surface.tests.host-ordering.algorithm.ablation.main_evidence')
old = import_module('surface.tests.host-ordering.algorithm.controlled_evidence')
c, base, rt = main.c, main.base, main.rt
ROOT, CORE, HERE = main.ROOT, main.CORE, main.HERE
require, same, decode, unique = main.require, main.same, main.decode, main.unique
FREEZES, INITIALIZERS = dict(main.FREEZES), main.INITIALIZERS
DEPENDENCIES = (*main.DEPENDENCIES, HERE + 'controlled_evidence.py', HERE + 'run_controlled.py')
PASSED = 'passed-ablation-controlled13-and-common-Count'
COUNTS = dict(commands=1797, provider_groups=14, contexts=79, policy_contexts=78, common_contexts=1,
    source_checks=79, full_APIs=79, selected_APIs=79, contexts_checked=79, provider_admissions=28,
    provider_snapshots=28, core_units=158, core_admissions=158, unit_snapshots=158,
    Reference_processes=158, Reference_observations=158, rust_exports=158, rust_builds=316, native_observations=316)
SEPARATE = dict(main36='separate-matching-prerequisite', misuse='not-qualified-here', editors='not-qualified-here',
    call_traces='not-instrumented', tokenization='not-run-here')
PROTECTED_ORIGINALS = main.PROTECTED_ORIGINALS


from surface.tests.cross_layer.native_commands import interface_command

def contracts():
    frozen = main.contracts(); plan = frozen['runtime_plan']['checkpoints'][1]
    same([plan[k] for k in ('actors', 'units', 'contexts', 'rust_builds')], [1797, 158, 79, 316], 'changed controlled checkpoint')
    return frozen


def groups(frozen):
    rows = old.histories(frozen['controlled'])
    ids = frozen['runtime_plan']['cohorts']['controlled_policy13']['ids'] + ['count-upper-bound']
    same(sorted(ids), sorted(rows), 'changed controlled identities')
    return [rows[name] for name in ids]


def fixtures(frozen, relative):
    return [old.provider_fixture(row, relative) for row in groups(frozen)]


def units(frozen):
    original = {item['history']: item for item in old.units(frozen['controlled'], frozen['behavior'])[::2]}
    return [dict(deepcopy(original[row['id']]), id=row['id'] + '-' + arm + '-' + style, arm=arm, style=style)
        for row in groups(frozen) for arm in (('common',) if row['cohort'] == 'count_wrapper' else c.ARM_IDS)
        for style in rt.STYLES]


def source_files(frozen):
    sources = main.source_files(frozen)
    # The common file is original W, not A2's copy, although their bytes agree.
    text = c.frozen_text(c.WRAPPERS)
    sources.append(dict(arm='common', files=[dict(logical='source.vive', canonical='$RUN_ROOT/sources/common/source.vive',
        kind='regular-file', mode='0644', text=text,
        original=dict(path=c.WRAPPERS, revision=c.FREEZES[c.WRAPPERS], git_blob=main._blob(text.encode())))]))
    return sources


def protection(frozen, relative):
    result = main.protection(frozen)
    common = source_files(frozen)[-1]['files'][0]
    result[common['canonical']] = {k: common[k] for k in ('kind', 'canonical', 'mode', 'text')}
    for row in fixtures(frozen, relative):
        result[row['path']] = dict(kind='regular-file', canonical=row['path'], mode='0644', text=row['text'])
    return result


def expected_api(arm, frozen, selected=True):
    if arm != 'common': return main.expected_api(arm, selected)
    plan = frozen['wrappers']; common = plan['api_common']
    if selected:
        row = next(r for r in frozen['controlled']['histories'] if r['id'] == 'count-upper-bound')
        return old.expected_api(row, frozen['controlled'], frozen['source_plan'])
    value = dict(profile=common['profile'], module=common['module'], domains=deepcopy(common['domains']),
        sums=deepcopy(common['sums']), functions={w['entry']: deepcopy(w['api']) for w in plan['wrappers']},
        hosts=deepcopy(frozen['source_plan']['host_schema']))
    return dict(**value, fingerprint=hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest())


def expected_context(arm, frozen):
    if arm != 'common': return main.expected_context(arm, frozen)
    source = c.frozen_text(c.WRAPPERS)
    match = re.search(r'^pub read_order_count\([^\n]+\)\->CountRead (\{\n.*?^\})', source, re.M | re.S)
    require(match is not None, 'changed frozen Count wrapper body')
    return dict(profile='scalar-0-readonly-host', revision=main._blob(source.encode()), validation='surface-check-passed',
        module='host_accessor_wrappers', entry='read_order_count', domains={'Count': [0, 4294967295]},
        sums={'CountRead': [['Err', []], ['Ok', ['Count']]]}, resources={}, callers=[], omitted_functions=10,
        functions={'read_order_count': dict(parameters=[['order', {'host': 'Order'}, 'view']], result='CountRead',
            public=True, body=match[1], calls=['host_order_count']),
            'host_order_count': dict(parameters=[['order', {'host': 'Order'}, 'view']], result='CountRead', public=False, body='Core binding')},
        boundaries=dict(signatures='not behavior summaries', custody='no flow-sensitive obligation map',
            core_admission='not-run', revision='source bytes only; compiler and libraries unbound'),
        hosts=deepcopy(frozen['source_plan']['host_schema'][:2]))


def reference_inputs(item): return old.reference_inputs(item)
def render_observer(item): return old.render_observer(item)


def prerequisite(main_receipt, report, frozen):
    """Validate the complete old receipt and every exercised shared object."""
    summary = main.validate_report(main_receipt, frozen)
    for path in main.DEPENDENCIES:
        same(report['source_objects'][path], main_receipt['source_objects'][path], 'changed Main36 exercised dependency: ' + path)
    same(report['tools'], main_receipt['tools'], 'changed Main36 tool paths/target')
    same(report['environment'], main_receipt['environment'], 'changed Main36 environment')
    same(report['source_files'][:6], main_receipt['source_files'], 'changed policy Source closures')
    return dict(file='$RUN_ROOT/prerequisite-main.json', source_revision=main_receipt['source_revision'],
        core_tools_built_from=main_receipt['core_tools_built_from'], artifacts_relative=main_receipt['artifacts_relative'],
        validated=summary, retained_files_verified=True)


def obligations(report, frozen):
    tools = report['tools']; result = []
    def add(label, argv, kind, cwd='$VIVE_ROOT', **facts):
        argv = interface_command(argv, native=report.get('native_backend') == 'c')
        timeout = 300 if kind == 'build' else 30 if kind in ('lean', 'rust-version', 'rust-cfg', 'native') else 180
        result.append(dict(label=label, argv=argv, kind=kind, cwd=cwd, timeout=timeout, **facts))
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'lean', '$VIVE_ROOT/core')
    add('rustc-version', [tools['rustc'], '-vV'], 'rust-version')
    add('rustc-target-cfg', [tools['rustc'], '--print', 'cfg', '--target', tools['target']], 'rust-cfg')
    all_units = units(frozen)
    for history in groups(frozen):
        identity = history['id']; provider = '$RUN_ROOT/' + identity + '/provider.vive'
        options = ['--core-library', provider, '--core-query', 'compiled', '--lake', tools['lake']]
        add(identity + '-provider-admit-before', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit', history=identity)
        add(identity + '-provider-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider', history=identity)
        arms = ('common',) if history['cohort'] == 'count_wrapper' else c.ARM_IDS
        entry = 'read_order_count' if history['cohort'] == 'count_wrapper' else 'run'
        for arm in arms:
            context = identity + '-' + arm; source = '$RUN_ROOT/sources/' + arm + '/source.vive'
            add(context + '-check', [tools['python'], '$VIVE_ROOT/surface/vive', 'check', source, *options], 'check', arm=arm)
            add(context + '-full-api', [tools['python'], '$VIVE_ROOT/surface/vive', 'api', source, *options], 'full-api', arm=arm)
            add(context + '-selected-api', [tools['python'], '$VIVE_ROOT/surface/vive', 'api', source, '--entry', entry, *options], 'selected-api', arm=arm)
            add(context + '-context', [tools['python'], '$VIVE_ROOT/surface/tools/context.py', source, '--entry', entry, '--format', 'structured', *options], 'context', arm=arm)
            for item in [u for u in all_units if u['history'] == identity and u['arm'] == arm]:
                unit = item['id']; directory = '$RUN_ROOT/' + unit; core = directory + '/generated.vive'
                add(unit + '-emit', [tools['python'], '$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', entry,
                    '--calls', item['style'], '--export-name', rt.SYMBOL, '--output', core, '--map', directory + '/source-map.json', *options], 'emit', unit=item)
                add(unit + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', core], 'admit', unit=item)
                add(unit + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', core], 'snapshot', unit=item)
                add(unit + '-reference', [tools['lake'], 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', core, directory + '/inputs.json'], 'reference', '$VIVE_ROOT/core', unit=item)
                add(unit + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', core, rt.SYMBOL], 'export', '$VIVE_ROOT/core', unit=item)
                for mode, flags in rt.MODES.items():
                    binary = directory + '/' + mode + '.bin'
                    add(unit + '-' + mode + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'], *flags,
                        '-Dwarnings', directory + '/observer.rs', '-o', binary], 'build', unit=item, mode=mode)
                    add(unit + '-' + mode + '-' + identity, [binary, '0'], 'native', unit=item, mode=mode, retire_after=True)
        add(identity + '-provider-admit-after', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit', history=identity)
        add(identity + '-provider-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider', history=identity)
    require(len(result) == 1797, 'changed controlled actor program')
    return result


def _snapshot(value, report, frozen, history, item=None, artifact=None):
    fixture = next(r for r in report['fixtures'] if r['id'] == history)
    old.check_snapshot(value, frozen['source_plan'], fixture, item, artifact)
    interface = value['interface']
    same(sorted(n['name'] for n in interface['nominals']), sorted(n['name'] for n in frozen['source_plan']['host_schema']), 'wrong complete schema set')
    if item:
        procs = unique(interface['procedures'], lambda p: p['name'], 'Core procedure')
        n = len(item['input_records'])
        require(all(f.get('valueInput', False) is False for f in procs[rt.SYMBOL]['formals'][n:]), 'fresh output became val')
        local = set(re.findall(r'^(?:private )?proc (\S+) in ', artifact['core'], re.M))
        require(set(procs) <= local | set(base.SIGNATURES) | {'ordering_host'}, 'unexpected Core procedure')
        rest = deepcopy(interface); rest['procedures'] = [p for p in interface['procedures'] if p['name'] not in local]
        base.check_provider(rest, frozen['source_plan'])
        for row in next(r['files'] for r in source_files(frozen) if r['arm'] == item['arm']):
            base.audit_bodies(row['text'], fixture['text'], artifact['core'])
        imports = re.findall(r'^import (\S+)$', artifact['core'], re.M)
        require(len(imports) == 1 and not PurePosixPath(imports[0]).is_absolute(), 'wrong fixture import')
        same(posixpath.normpath(posixpath.join(report['artifacts_relative'], item['id'], imports[0])),
            report['artifacts_relative'] + '/' + history + '/provider.vive', 'retargeted generated fixture import')


def validate_actor(spec, row, artifact, report, frozen, main_receipt):
    require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed controlled actor')
    require(type(row.get('stdout')) is str and type(row.get('stderr')) is str and not row['stderr'], 'lost/unexpected streams')
    same(row['label'], spec['label'], 'wrong actor label'); same(row['argv'], spec['argv'], 'wrong actor argv'); same(row['cwd'], spec['cwd'], 'wrong actor cwd')
    same(row['protected_before'], report['protection'], 'changed protection before actor'); same(row['protected_after'], report['protection'], 'changed protection after actor')
    kind, text = spec['kind'], row['stdout']; arm, item = spec.get('arm'), spec.get('unit')
    if kind in ('lean', 'rust-version', 'rust-cfg'):
        previous = next(r for r in main_receipt['commands'] if r['label'] == spec['label'])
        same(text, previous['stdout'], 'fresh tool identity differs from Main36')
        same(row['argv'], previous['argv'], 'tool invocation differs from Main36')
    elif kind == 'provider': _snapshot(decode(text), report, frozen, spec['history'])
    elif kind == 'check':
        same(decode(text), dict(status='checked', profile='scalar-0-readonly-host', core_admission='not-run',
            functions=12 if arm == 'common' else 13 if arm in ('A2', 'A3') else 7), 'wrong Source check shape')
    elif kind in ('full-api', 'selected-api'): same(decode(text), expected_api(arm, frozen, kind == 'selected-api'), 'wrong exact API')
    elif kind == 'context': same(decode(text), expected_context(arm, frozen), 'wrong exact context')
    elif kind == 'snapshot':
        same(decode(text), artifact['snapshot'], 'raw snapshot differs'); _snapshot(artifact['snapshot'], report, frozen, item['history'], item, artifact)
    elif kind == 'reference':
        same(artifact['inputs'], reference_inputs(item), 'wrong original input tape')
        same(decode(text), old.reference_expected(item, frozen['controlled']), 'wrong frozen Reference answer')
        same(artifact['reference'], decode(text), 'raw Reference differs')
    elif kind == 'export':
        require(bool(text.strip()), 'empty Rust export'); same(artifact['rust'], text, 'raw Rust differs')
        same(artifact['observer'], render_observer(item), 'changed input-only observer')
    elif kind == 'native': same(decode(text), old.native_expected(item['rows'][0], frozen['controlled']), 'wrong literal/allocator/input native observation')
    elif kind == 'emit' and item['arm'] == 'common':
        same(text, '', 'emission used stdout'); core = artifact['core']; require(type(core) is str and core.strip(), 'missing Core')
        mapping = artifact['map']; require(mapping['source'] == 'source.vive' and type(mapping['mappings']) is list and mapping['mappings'], 'missing map')
        lines = c.frozen_text(c.WRAPPERS).splitlines()
        for r in mapping['mappings']:
            require(all(type(r.get(k)) is int and r[k] > 0 for k in ('core_line', 'line', 'column')), 'bad common map')
            require(r.get('source', 'source.vive') == 'source.vive' and r['core_line'] <= len(core.splitlines()) and r['line'] <= len(lines) and r['column'] <= len(lines[r['line'] - 1]) + 1, 'common map outside source')
    else: main.validate_actor(spec, row, artifact, report, frozen)


def git_obligations(report):
    rev, build = report['source_revision'], report['core_tools_built_from']
    head = (['rev-parse', 'HEAD'], rev + '\n'); status = (['status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS], '')
    rows = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
        (['diff', build, rev, '--', 'core'], ''), (['check-ignore', report['artifacts_relative']], report['artifacts_relative'] + '\n')]
    rows += [(['rev-parse', rev + ':' + p], report['source_objects'][p] + '\n') for p in DEPENDENCIES]
    rows += [(['show', pin + ':' + p], c.frozen_text(p, pin)) for p, pin in c.receipt_freezes(report).items()]
    for _ in range(1797): rows += [head, status, head, status]
    return [*rows, head, status]


def validate_report(report, frozen, main_receipt):
    try: return _validate(report, frozen, main_receipt)
    except (KeyError, TypeError, IndexError, AttributeError, RuntimeError) as error:
        raise ValueError('malformed controlled ablation receipt: ' + str(error)) from error


def _validate(report, frozen, main_receipt):
    same(frozen, contracts(), 'changed frozen contracts'); same(report['contracts'], frozen, 'changed retained contracts')
    same(report['status'], PASSED, 'not complete'); same(report['coverage'], COUNTS, 'wrong coverage'); same(report['separate_cohorts'], SEPARATE, 'overstated scope')
    require(all(report[k] is True for k in ('source_execution', 'reference_execution', 'native_execution', 'artifacts_verified')), 'incomplete execution')
    same(report['environment'], dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'), 'wrong environment')
    for key in ('source_revision', 'core_tools_built_from'):
        value = report[key]; require(type(value) is str and re.fullmatch('[0-9a-f]{40}', value), 'nonimmutable pin')
        same(rt.git_read('rev-parse', '--verify', value + '^{commit}').strip(), value, 'unknown pin')
    same(rt.git_read('diff', report['core_tools_built_from'], report['source_revision'], '--', 'core'), '', 'stale Core build')
    old.artifact_relative(report['artifacts_relative'])
    same(sorted(report['source_objects']), sorted(DEPENDENCIES), 'wrong dependency set')
    for p in DEPENDENCIES: same(rt.git_read('rev-parse', report['source_revision'] + ':' + p).strip(), report['source_objects'][p], 'wrong source object')
    same(report['source_files'], source_files(frozen), 'changed Source inventories')
    same(report['main_prerequisite'], prerequisite(main_receipt, report, frozen), 'wrong prerequisite binding')
    same(report['freezes'], [dict(path=p, revision=r) for p, r in c.receipt_freezes(report).items()], 'wrong freezes')
    same(report['fixtures'], fixtures(frozen, report['artifacts_relative']), 'wrong one-body fixtures')
    same(report['protection'], protection(frozen, report['artifacts_relative']), 'wrong source/provider protection')
    same(report['protection_after'], report['protection'], 'changed final protection')
    same(report['initializers_before'], [dict(path=p, present=False) for p in INITIALIZERS], 'unreviewed initializer')
    same(report['initializers_after'], report['initializers_before'], 'initializer changed')
    specs = obligations(report, frozen); commands = unique(report['commands'], lambda r: r['label'], 'controlled actor')
    same(list(commands), [r['label'] for r in specs], 'missing/extra/reordered actor')
    artifacts = unique(report['artifacts'], lambda r: r['id'], 'controlled unit')
    same(list(artifacts), [u['id'] for u in units(frozen)], 'wrong unit set/order')
    for spec in specs: validate_actor(spec, commands[spec['label']], artifacts[spec['unit']['id']] if 'unit' in spec else None, report, frozen, main_receipt)
    for row in groups(frozen):
        same(decode(commands[row['id'] + '-provider-before']['stdout']), decode(commands[row['id'] + '-provider-after']['stdout']), 'provider changed')
    for artifact in artifacts.values(): main._artifact_files(artifact)
    guards = git_obligations(report); require(type(report['git_commands']) is list and len(report['git_commands']) == len(guards), 'missing Git guards')
    for i, (row, (argv, stdout)) in enumerate(zip(report['git_commands'], guards)):
        require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed guard')
        same(row['label'], 'git-' + str(i), 'guard order'); same(row['argv'], ['git', *argv], 'guard argv'); same(row['cwd'], '$VIVE_ROOT', 'guard cwd')
        same(row['stdout'], stdout, 'guard stdout'); same(row['stderr'], '', 'guard stderr')
    endings = [(i + 1, s) for i, s in enumerate(specs) if s.get('retire_after')]
    require(type(report['cleanup']) is list and len(report['cleanup']) == 316, 'missing cleanup')
    for row, (count, spec) in zip(report['cleanup'], endings):
        same(row['path'], spec['argv'][0], 'wrong retired output'); same(row['after_label'], spec['label'], 'wrong last consumer')
        require(type(row['completed_commands']) is int and row['completed_commands'] == count, 'delayed retirement')
        require(row['removed'] is True and row['absent_after'] is True, 'output remains'); same(row['active_consumers'], [], 'active consumer')
        require(all(type(row[k]) is int and row[k] >= 0 for k in ('recovered_bytes', 'recovered_allocated_bytes')), 'bad byte counts')
    same(report['remaining_outputs'], [], 'remaining outputs')
    for key in ('recovered_bytes', 'recovered_allocated_bytes'):
        require(type(report[key]) is int and report[key] == sum(r[key] for r in report['cleanup']), 'wrong cleanup total')
    return dict(policy_histories=13, policy_arms=6, common_histories=1, units=158, Reference=158, native=316, builds=316, commands=1797)
