"""Strict Main36 ablation receipts; synthetic validation is not execution.

Frozen literals, original-object observers and checked-schema helpers are reused.
Git/object reads bind retained claims to source, not to an authenticated machine
execution. No compiler, Reference, native program or tokenizer runs here.
"""
from copy import deepcopy
from importlib import import_module
import hashlib
import json
import math
from pathlib import PurePosixPath
import posixpath
import re

c = import_module('surface.tests.host-ordering.algorithm.ablation.contracts')
base = import_module('surface.tests.host-ordering.algorithm.evidence')
rt = base.rt
ROOT, CORE = rt.ROOT, rt.CORE
require, same, unique = rt.require, rt.same, rt.unique
HERE = c.HERE
FREEZES = dict(c.FREEZES)
DEPENDENCIES = tuple(dict.fromkeys((
    'core', 'surface/compiler', 'surface/tools', 'surface/vive',
    'surface/tests/cross_layer/processes.py',
    'surface/tests/host-ordering/HostReference.lean',
    'surface/tests/host-ordering/check_core.py', 'surface/tests/host-ordering/evidence.py',
    'surface/tests/host-ordering/run_native.py', 'surface/tests/host-ordering/run_source_runtime.py',
    c.BASE + 'evidence.py', c.BASE + 'run_algorithm.py',
    c.BASE + 'comparison_evidence.py', c.BASE + 'run_comparison.py',
    c.BASE + 'controlled_evidence.py', c.BASE + 'accessor_observer.py', c.BASE + 'run_controlled.py',
    HERE + 'contracts.py', HERE + 'main_evidence.py', HERE + 'run_main.py', *FREEZES)))
INITIALIZERS = (*base.INITIALIZERS, HERE + '__init__.py')
COUNTS = dict(commands=979, arms=6, contexts=6, core_units=12,
    source_checks=6, full_APIs=6, selected_APIs=6, contexts_checked=6,
    provider_admissions=2, provider_snapshots=2, core_admissions=12,
    unit_snapshots=12, Reference_processes=12, Reference_observations=432,
    rust_exports=12, rust_builds=24, native_observations=864)
SEPARATE = dict(controlled_policy13='unrun-in-this-checkpoint', common_count='unrun-in-this-checkpoint',
    misuse='not-qualified-here', editors='not-qualified-here', tokenization='not-run-here')
PASSED = 'passed-ablation-main36-six-arms-two-styles'
FILES = ('generated.vive', 'source-map.json', 'inputs.json', 'generated.rs', 'observer.rs')
PROTECTED_ORIGINALS = (c.PROVIDER, c.HOST)


from surface.tests.cross_layer.native_commands import interface_command

def decode(text):
    require(type(text) is str, 'JSON stream must be text')
    def fields(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'duplicate JSON field: ' + key)
            result[key] = value
        return result
    def invalid(value): raise ValueError('nonfinite JSON number: ' + value)
    def finite_float(value):
        parsed = float(value)
        require(math.isfinite(parsed), 'nonfinite JSON number: ' + value)
        return parsed
    return json.loads(text, object_pairs_hook=fields, parse_constant=invalid, parse_float=finite_float)


def contracts():
    result = c.load_contracts()
    main = result['runtime_plan']['checkpoints'][0]
    same({k: main[k] for k in ('id', 'units', 'actors', 'Reference_observations', 'native_observations', 'rust_builds')},
         dict(id='main36', units=12, actors=979, Reference_observations=432, native_observations=864, rust_builds=24),
         'changed frozen Main36 program')
    return result


def units(frozen):
    original = base.units(frozen['algorithm'], frozen['behavior'])[0]
    return [dict(deepcopy(original), id=arm + '-' + style, arm=arm, style=style, entry='run')
            for arm in c.ARM_IDS for style in rt.STYLES]


def reference_inputs(item):
    return rt.reference_inputs(item)


def render_observer(item):
    return rt.render_observer(item)


def source_files(frozen):
    same([row['id'] for row in frozen['runtime_plan']['arms']], list(c.ARM_IDS), 'wrong arm order')
    return [dict(arm=arm, files=[dict(logical=row['name'],
        canonical='$RUN_ROOT/sources/' + arm + '/' + row['name'], kind=row['kind'], mode=row['mode'], text=row['text'],
        original={key: row[key] for key in ('path', 'revision', 'git_blob')}) for row in c.arm_sources(arm)])
        for arm in c.ARM_IDS]


def protection(frozen):
    result = {'$VIVE_ROOT/' + row['path']: dict(kind=row['kind'], canonical='$VIVE_ROOT/' + row['path'],
              mode=row['mode'], text=row['text']) for row in c.provider_sources()}
    for arm in source_files(frozen):
        for row in arm['files']:
            result[row['canonical']] = {key: row[key] for key in ('kind', 'canonical', 'mode', 'text')}
    return result


def expected_api(arm, selected=True):
    return c.expected_api(arm, selected)


def _blob(data):
    """Existing Git SHA-1 blob identity, as used by the Source context API."""
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def expected_context(arm, frozen):
    files = c.arm_sources(arm); source = files[0]['text']; linked = len(files) > 1
    wrappers = arm in ('A2', 'A3')
    local_prefix = 'host_algorithm.' if linked else ''
    read_prefix = 'host_accessor_wrappers.' if wrappers else local_prefix
    code, count = local_prefix + 'Code', read_prefix + 'Count'
    reply, count_read, bit_read = local_prefix + 'Reply', read_prefix + 'CountRead', read_prefix + 'BitRead'
    mapping = frozen['design']['wrapper_map']
    calls = [mapping[name].replace('a.', 'host_accessor_wrappers.', 1) if wrappers else name for name in base.SIGNATURES]
    start = source.index('pub run('); body = source[source.index('{', start):source.rfind('}') + 1]
    functions = {'run': dict(parameters=[['order', {'host': 'Order'}, 'view'], ['index', {'host': 'Index'}, 'view']],
        result=reply, public=True, body=body, calls=sorted(calls))}
    if linked: functions['run'].update(source='source.vive', module_public=True)
    for name, called in zip(base.SIGNATURES, calls):
        parameters = [[formal, count] if kind == 'word' else [formal, {'host': kind}, 'view']
                      for formal, kind in base.SIGNATURES[name]]
        record = dict(parameters=parameters, result=count_read if base.RESULTS[name] == 'CountRead' else bit_read,
                      public=False, body=('omitted; use --expand ' + called) if wrappers else 'Core binding')
        if linked: record.update(source='host_accessor_wrappers.vive' if wrappers else 'source.vive', module_public=wrappers)
        functions[called] = record
    raw = source.encode('utf-8')
    if linked:
        manifest = json.dumps({r['name']: r['text'] for r in files}, sort_keys=True, separators=(',', ':'), ensure_ascii=False)
        raw = b'vive-module-source-graph-v1\0' + manifest.encode('utf-8')
    answer = dict(profile='scalar-0-readonly-host', revision=_blob(raw), validation='surface-check-passed',
        module='host_algorithm', entry='run', domains={count: [0, 4294967295], code: [0, 2]},
        sums={count_read: [['Err', []], ['Ok', [count]]], bit_read: [['Err', []], ['Ok', ['Bool']]],
              reply: [['Err', [code]], ['Ok', [code]]]}, resources={}, functions=functions, callers=[],
        omitted_functions=6 if wrappers else 0,
        boundaries=dict(signatures='not behavior summaries', custody='no flow-sensitive obligation map',
            core_admission='not-run', revision=('complete module source graph' if linked else 'source bytes only') + '; compiler and libraries unbound'),
        hosts=deepcopy(frozen['source_plan']['host_schema']))
    if linked: answer['revision_scope'] = 'complete-module-source-graph'
    return answer


def obligations(report, frozen):
    tools = report['tools']; provider = '$VIVE_ROOT/' + c.PROVIDER
    options = ['--core-library', provider, '--core-query', 'compiled', '--lake', tools['lake']]
    result = []
    def add(label, argv, kind, cwd='$VIVE_ROOT', **facts):
        argv = interface_command(argv, native=report.get('native_backend') == 'c')
        timeout = 300 if kind == 'build' else 30 if kind in ('lean', 'rust-version', 'rust-cfg', 'native') else 180
        result.append(dict(label=label, argv=argv, kind=kind, cwd=cwd, timeout=timeout, **facts))
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'lean', '$VIVE_ROOT/core')
    add('rustc-version', [tools['rustc'], '-vV'], 'rust-version')
    add('rustc-target-cfg', [tools['rustc'], '--print', 'cfg', '--target', tools['target']], 'rust-cfg')
    add('provider-admit-before', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit')
    add('provider-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider')
    all_units = units(frozen)
    for arm in c.ARM_IDS:
        source = '$RUN_ROOT/sources/' + arm + '/source.vive'
        add(arm + '-check', [tools['python'], '$VIVE_ROOT/surface/vive', 'check', source, *options], 'check', arm=arm)
        add(arm + '-full-api', [tools['python'], '$VIVE_ROOT/surface/vive', 'api', source, *options], 'full-api', arm=arm)
        add(arm + '-selected-api', [tools['python'], '$VIVE_ROOT/surface/vive', 'api', source, '--entry', 'run', *options], 'selected-api', arm=arm)
        add(arm + '-context', [tools['python'], '$VIVE_ROOT/surface/tools/context.py', source, '--entry', 'run', '--format', 'structured', *options], 'context', arm=arm)
        for item in [u for u in all_units if u['arm'] == arm]:
            identity = item['id']; directory = '$RUN_ROOT/' + identity; generated = directory + '/generated.vive'
            add(identity + '-emit', [tools['python'], '$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', 'run',
                '--calls', item['style'], '--export-name', rt.SYMBOL, '--output', generated, '--map', directory + '/source-map.json', *options], 'emit', unit=item)
            add(identity + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', generated], 'admit', unit=item)
            add(identity + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', generated], 'snapshot', unit=item)
            add(identity + '-reference', [tools['lake'], 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', generated, directory + '/inputs.json'], 'reference', '$VIVE_ROOT/core', unit=item)
            add(identity + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', generated, rt.SYMBOL], 'export', '$VIVE_ROOT/core', unit=item)
            for mode, flags in rt.MODES.items():
                binary = directory + '/' + mode + '.bin'
                add(identity + '-' + mode + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'], *flags,
                    '-Dwarnings', directory + '/observer.rs', '-o', binary], 'build', unit=item, mode=mode)
                for i, row in enumerate(frozen['behavior']['cases']):
                    add(identity + '-' + mode + '-' + row['id'], [binary, str(i)], 'native', unit=item, mode=mode,
                        row=row, retire_after=i == 35)
    add('provider-admit-after', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit')
    add('provider-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider')
    require(len(result) == COUNTS['commands'], 'changed Main36 actor program')
    return result


def _snapshot(value, frozen, report, item=None, artifact=None):
    require(type(value) is dict and type(value['version']) is int and value['version'] == 1, 'wrong snapshot version')
    entry = '$VIVE_ROOT/' + c.PROVIDER
    sources = [['$VIVE_ROOT/' + row['path'], row['text']] for row in c.provider_sources()]
    interface = value['interface']; old = frozen['source_plan']
    same(sorted(n['name'] for n in interface['nominals']), sorted(n['name'] for n in old['host_schema']), 'wrong complete nominal set')
    if item is None: base.check_provider(interface, old)
    else:
        entry = '$RUN_ROOT/' + item['id'] + '/generated.vive'; sources = [[entry, artifact['core']], *sources]
        rt.check_declaration(interface, item, old)
        procedures = unique(interface['procedures'], lambda p: p['name'], 'checked procedure')
        formals = procedures[rt.SYMBOL]['formals']
        require(all(f.get('valueInput', False) is False for f in formals[2:]), 'fresh output became a val input')
        local = set(re.findall(r'^(?:private )?proc (\S+) in ', artifact['core'], re.M))
        require(set(procedures) <= local | set(base.SIGNATURES) | {'ordering_host'}, 'unexpected checked procedure')
        provider = deepcopy(interface); provider['procedures'] = [p for p in interface['procedures'] if p['name'] not in local]
        base.check_provider(provider, old)
        for row in c.arm_sources(item['arm']): base.audit_bodies(row['text'], c.frozen_text(c.PROVIDER), artifact['core'])
        imports = re.findall(r'^import (\S+)$', artifact['core'], re.M)
        require(len(imports) == 1 and not PurePosixPath(imports[0]).is_absolute(), 'wrong generated provider import')
        resolved = posixpath.normpath(posixpath.join(report['artifacts_relative'], item['id'], imports[0]))
        same(resolved, c.PROVIDER, 'generated import resolves to another provider')
    same(value['entry'], entry, 'wrong snapshot entry'); same(value['sources'], sources, 'changed ordered Core closure')


def _map(value, core, arm):
    require(type(value) is dict and value.get('source') == 'source.vive' and type(value.get('mappings')) is list and value['mappings'], 'missing Source map')
    sources = {r['name']: r['text'].splitlines() for r in c.arm_sources(arm)}
    for row in value['mappings']:
        require(type(row) is dict and all(type(row.get(k)) is int and row[k] > 0 for k in ('core_line', 'line', 'column')), 'bad map coordinates')
        require(row['core_line'] <= len(core.splitlines()), 'map points beyond Core text')
        name = row.get('source', 'source.vive')
        require(name in sources and row['line'] <= len(sources[name]), 'map points outside actual Source graph')
        require(row['column'] <= len(sources[name][row['line'] - 1]) + 1, 'map column outside Source text')


def validate_actor(spec, row, artifact, report, frozen):
    require(type(row) is dict and type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row,
            'failed/incomplete Main36 actor')
    require(type(row.get('argv')) is list and all(type(x) is str for x in row['argv']), 'invalid actor argv')
    require(type(row.get('stdout')) is str and type(row.get('stderr')) is str and not row['stderr'], 'missing/unexpected actor streams')
    same(row['label'], spec['label'], 'wrong actor label'); same(row['argv'], spec['argv'], 'wrong actor argv'); same(row['cwd'], spec['cwd'], 'wrong actor cwd')
    same(row['protected_before'], report['protection'], 'changed protection before actor')
    same(row['protected_after'], report['protection'], 'changed protection after actor')
    text, kind = row['stdout'], spec['kind']; arm = spec.get('arm'); item = spec.get('unit')
    if kind == 'lean': require(text.startswith('Lean (version '), 'missing actual Lean identity')
    elif kind == 'rust-version':
        hosts = [s[6:] for s in text.splitlines() if s.startswith('host: ')]
        require(text.startswith('rustc ') and len(hosts) == 1 and re.fullmatch('[A-Za-z0-9_.-]+', hosts[0]) is not None, 'missing actual Rust native target')
        if report['tools']['target'] != 'pending': same(hosts, [report['tools']['target']], 'wrong actual Rust native target')
    elif kind == 'rust-cfg':
        lines = text.splitlines()
        require('target_pointer_width="64"' in lines and 'target_os="linux"' in lines, 'observer requires native 64-bit Linux')
    elif kind == 'admit': require(text.startswith('checked '), 'missing actual Core admission')
    elif kind == 'provider': _snapshot(decode(text), frozen, report)
    elif kind == 'check': same(decode(text), dict(status='checked', profile='scalar-0-readonly-host', functions=13 if arm in ('A2', 'A3') else 7, core_admission='not-run'), 'wrong Source check shape')
    elif kind in ('full-api', 'selected-api'): same(decode(text), expected_api(arm, kind == 'selected-api'), 'wrong exact API scope/identity')
    elif kind == 'context': same(decode(text), expected_context(arm, frozen), 'wrong exact materialized Source context')
    elif kind == 'emit':
        same(text, '', 'emission unexpectedly used stdout')
        require(type(artifact['core']) is str and bool(artifact['core'].strip()), 'missing generated Core')
        _map(artifact['map'], artifact['core'], item['arm'])
    elif kind == 'snapshot':
        same(decode(text), artifact['snapshot'], 'raw generated snapshot differs'); _snapshot(artifact['snapshot'], frozen, report, item, artifact)
    elif kind == 'reference':
        same(artifact['inputs'], rt.reference_inputs(item), 'wrong original Reference tape')
        same(decode(text), base.reference_expected(frozen['behavior']), 'wrong original Reference literals')
        same(artifact['reference'], decode(text), 'raw/retained Reference differs')
    elif kind == 'export':
        require(bool(text.strip()), 'empty Rust export'); same(artifact['rust'], text, 'raw/retained Rust differs')
        same(artifact['observer'], rt.render_observer(item), 'changed input-only observer')
    elif kind == 'build': same(text, '', 'Rust build unexpectedly used stdout')
    elif kind == 'native': same(decode(text), base.native_expected(spec['row']), 'wrong native literal/input/allocator observation')
    else: raise ValueError('unknown Main36 actor kind')


def git_obligations(report):
    revision, build = report['source_revision'], report['core_tools_built_from']
    head = (['rev-parse', 'HEAD'], revision + '\n')
    status = (['status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS], '')
    result = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
        (['diff', build, revision, '--', 'core'], ''), (['check-ignore', report['artifacts_relative']], report['artifacts_relative'] + '\n')]
    result += [(['rev-parse', revision + ':' + path], report['source_objects'][path] + '\n') for path in DEPENDENCIES]
    result += [(['show', freeze + ':' + path], c.frozen_text(path, freeze)) for path, freeze in c.receipt_freezes(report).items()]
    for _ in range(COUNTS['commands']): result += [head, status, head, status]
    return [*result, head, status]


def _artifact_files(artifact):
    states = artifact['files']; same(sorted(states), sorted(FILES), 'missing/extra retained artifact files')
    for name in FILES:
        row = states[name]; canonical = '$RUN_ROOT/' + artifact['id'] + '/' + name
        same({k: row[k] for k in ('kind', 'canonical', 'mode')}, dict(kind='regular-file', canonical=canonical, mode='0644'), 'artifact kind/mode/path changed')
        require(type(row['text']) is str, 'lost artifact text')
        if name in ('source-map.json', 'inputs.json'):
            same(decode(row['text']), artifact['map' if name == 'source-map.json' else 'inputs'], 'retained JSON artifact differs')
        else: same(row['text'], artifact[{'generated.vive': 'core', 'generated.rs': 'rust', 'observer.rs': 'observer'}[name]], 'retained source artifact differs')


def validate_report(report, frozen):
    try: return _validate_report(report, frozen)
    except (KeyError, TypeError, IndexError, AttributeError, RuntimeError) as error:
        raise ValueError('malformed ablation Main36 receipt: ' + str(error)) from error


def _validate_report(report, frozen):
    same(frozen, contracts(), 'changed supplied frozen contracts')
    same(report['contracts'], frozen, 'changed retained contracts')
    same(report['status'], PASSED, 'not a completed Main36 checkpoint')
    same(report['coverage'], COUNTS, 'wrong Main36 coverage'); same(report['separate_cohorts'], SEPARATE, 'overstated separate scope')
    require(all(report[k] is True for k in ('source_execution', 'reference_execution', 'native_execution', 'artifacts_verified')), 'incomplete execution/artifact scope')
    same(report['environment'], dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'), 'wrong current environment')
    same(report['initializers_before'], [dict(path=p, present=False) for p in INITIALIZERS], 'unreviewed package initializer')
    same(report['initializers_after'], report['initializers_before'], 'initializer changed')
    for key in ('source_revision', 'core_tools_built_from'):
        value = report[key]; require(type(value) is str and re.fullmatch('[0-9a-f]{40}', value) is not None, 'non-immutable source/tool pin')
        same(rt.git_read('rev-parse', '--verify', value + '^{commit}').strip(), value, 'unknown source/tool revision')
    same(rt.git_read('diff', report['core_tools_built_from'], report['source_revision'], '--', 'core'), '', 'Core differs from actual build')
    relative = report['artifacts_relative']; path = PurePosixPath(relative)
    require(type(relative) is str and not path.is_absolute() and path.as_posix() == relative and len(path.parts) > 1 and path.parts[0] == '.local' and '..' not in path.parts, 'invalid isolated artifact path')
    same(sorted(report['source_objects']), sorted(DEPENDENCIES), 'wrong executed dependencies')
    for path in DEPENDENCIES:
        value = report['source_objects'][path]
        require(type(value) is str and re.fullmatch('[0-9a-f]{40}', value) is not None, 'invalid source object')
        same(rt.git_read('rev-parse', report['source_revision'] + ':' + path).strip(), value, 'source object differs')
    same(report['freezes'], [dict(path=p, revision=r) for p, r in c.receipt_freezes(report).items()], 'wrong frozen pins')
    same(report['source_files'], source_files(frozen), 'wrong exact arm source inventories')
    same(report['protection'], protection(frozen), 'wrong source/provider protection')
    same(report['protection_after'], report['protection'], 'final source/provider protection changed')
    tools = report['tools']; same(sorted(tools), ['lake', 'python', 'rustc', 'target'], 'wrong tool fields')
    require(all(type(v) is str and v for v in tools.values()) and tools['target'] != 'pending' and re.fullmatch('[A-Za-z0-9_.-]+', tools['target']) is not None, 'invalid tool identity')
    for name in ('lake', 'python', 'rustc'):
        require(tools[name].startswith(('/', '$VIVE_ROOT/')) and '\x00' not in tools[name], 'tool path is not absolute')
    specs = obligations(report, frozen)
    commands = unique(report['commands'], lambda r: r['label'], 'Main36 actor')
    same(list(commands), [s['label'] for s in specs], 'missing/extra/misordered Main36 actors')
    artifacts = unique(report['artifacts'], lambda r: r['id'], 'Main36 artifact')
    same(list(artifacts), [u['id'] for u in units(frozen)], 'missing/extra/misordered units')
    for spec in specs:
        artifact = artifacts[spec['unit']['id']] if 'unit' in spec else None
        validate_actor(spec, commands[spec['label']], artifact, report, frozen)
    same(decode(commands['provider-before']['stdout']), decode(commands['provider-after']['stdout']), 'provider changed during checkpoint')
    for artifact in artifacts.values(): _artifact_files(artifact)
    guards = git_obligations(report)
    require(type(report['git_commands']) is list and len(report['git_commands']) == len(guards), 'missing/extra Git guards')
    for index, (row, (argv, stdout)) in enumerate(zip(report['git_commands'], guards)):
        require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed Git guard')
        same(row['label'], 'git-' + str(index), 'misordered Git guard'); same(row['argv'], ['git', *argv], 'wrong Git argv')
        same(row['cwd'], '$VIVE_ROOT', 'wrong Git cwd'); same(row['stdout'], stdout, 'wrong Git output'); same(row['stderr'], '', 'unexpected Git stderr')
    endings = [(index + 1, spec) for index, spec in enumerate(specs) if spec.get('retire_after')]
    cleanup = report['cleanup']; require(type(cleanup) is list and len(cleanup) == 24, 'wrong cleanup coverage')
    for row, (count, spec) in zip(cleanup, endings):
        same(row['path'], spec['argv'][0], 'wrong retired binary'); same(row['after_label'], spec['label'], 'cleanup did not follow last consumer')
        require(type(row['completed_commands']) is int and row['completed_commands'] == count, 'cleanup was delayed beyond profile')
        require(row['removed'] is True and row['absent_after'] is True, 'owned binary remains')
        same(row['active_consumers'], [], 'cleanup has active consumers')
        require(all(type(row[k]) is int and row[k] >= 0 for k in ('recovered_bytes', 'recovered_allocated_bytes')), 'invalid cleanup bytes')
    same(report['remaining_outputs'], [], 'owned outputs remain')
    for key in ('recovered_bytes', 'recovered_allocated_bytes'):
        require(type(report[key]) is int and report[key] == sum(row[key] for row in cleanup), 'wrong recovered-byte total')
    return dict(arms=6, styles=2, Reference=432, native=864, builds=24, commands=979,
                controlled_policy13='unrun-in-this-checkpoint', common_count='unrun-in-this-checkpoint')
