"""Frozen accessor literals and strict receipts, separate from ordering policy.

The reused host constructors, allocator observer and process transport are trusted
infrastructure. Expected public words are the earlier authored packet, never an
accessor implementation, generated declaration or observed answer.
"""
from copy import deepcopy
from functools import lru_cache
import hashlib
from importlib import import_module
import json
from pathlib import Path
import re

base = import_module('surface.tests.host-ordering.algorithm.evidence')
observer = import_module('surface.tests.host-ordering.algorithm.accessor_observer')
rt = base.rt
require, same, decode, unique = rt.require, rt.same, rt.decode, rt.unique
ROOT, CORE = rt.ROOT, rt.CORE
BASE = base.BASE
PLAN = BASE + 'accessor-source-plan.json'
SOURCE = BASE + 'accessor-wrappers.vive'
PROVIDER, HOST, OLD_PLAN, BEHAVIOR = base.PROVIDER, base.HOST, base.OLD_PLAN, base.BEHAVIOR
CONTRACT, OBSERVER = base.PLAN, BASE + 'accessor_observer.py'
FREEZES = {PLAN: '8151c063337ddf4ce80d449cad6d1de76431e447',
           SOURCE: '2d069a776f8e3a7a5f79813207676d929a9eeb8e',
           PROVIDER: base.FREEZES[PROVIDER], HOST: base.FREEZES[HOST],
           OLD_PLAN: base.FREEZES[OLD_PLAN], BEHAVIOR: base.FREEZES[BEHAVIOR],
           CONTRACT: base.FREEZES[CONTRACT], OBSERVER: '58bdb7894be37599bd344b6c4609cb01e726e2f3'}
DEPENDENCIES = ('core', 'surface/compiler', 'surface/tools', 'surface/vive',
    'surface/tests/cross_layer/processes.py', PLAN, SOURCE, PROVIDER, OLD_PLAN, BEHAVIOR, CONTRACT, OBSERVER,
    'surface/tests/host-ordering/check_core.py', 'surface/tests/host-ordering/evidence.py',
    'surface/tests/host-ordering/run_native.py', 'surface/tests/host-ordering/run_source_runtime.py',
    'surface/tests/host-ordering/HostReference.lean', BASE + 'evidence.py', BASE + 'run_algorithm.py',
    BASE + 'accessor_evidence.py', BASE + 'run_accessors.py')
INITIALIZERS = base.INITIALIZERS
COUNTS = dict(commands=167, source_programs=1, source_checks=1, selected_apis=6, full_apis=1, contexts=1,
              provider_admissions=1, provider_snapshots=2, core_units=12, core_admissions=12,
              unit_snapshots=12, Reference_observations=34, rust_exports=12, rust_builds=24, native_observations=68)
PASSED = 'passed-Source-accessor16-and-entry-boundary'
SEPARATE = dict(controlled8='unrun', ordinary_errors6='unrun', misuse='unrun')


from surface.tests.cross_layer.native_commands import interface_command

@lru_cache(maxsize=8)
def frozen(path):
    require(path in FREEZES, 'unreviewed accessor input')
    return rt.git_read('show', FREEZES[path] + ':' + path)


def contracts():
    return [decode(frozen(path)) for path in (PLAN, OLD_PLAN, BEHAVIOR)]


def literals(plan):
    rows = [*plan['cases'], plan['entry_boundary']]
    require(len(rows) == 17 and len(plan['cases']) == 16, 'wrong accessor literal cohort')
    result = unique(rows, lambda row: row['id'], 'accessor literal')
    earlier = decode(frozen(CONTRACT))['accessor_literals']['cases']
    same([dict(id=r['id'], accessor=next(w['accessor'] for w in plan['wrappers'] if w['entry'] == r['entry']),
               input=r['input'], words=r['words'], expected=r['source']) for r in plan['cases']], earlier,
         'wrapper literals differ from the earlier independent contract')
    for row in rows:
        public = row['public']
        require(type(public['ok']) is bool and type(public['words']) is list and
                all(type(v) is int and 0 <= v <= observer.U64_MAX for v in public['words']), 'malformed public word literal')
        require(type(row['words']) is dict and all(type(v) is int and 0 <= v <= observer.U64_MAX for v in row['words'].values()), 'invalid physical argument')
        outcome, payload = row['source']['outcome'], row['source']['payload']
        if outcome == 'entry-domain-trap':
            same(public, dict(ok=False, words=[]), 'entry trap became an ordinary read error')
            same(payload, [], 'entry trap has a Source payload')
        elif outcome == 'err':
            same(payload, [], 'read error must be nullary'); same(public, dict(ok=True, words=[0, 0]), 'nullary error padding changed')
        else:
            require(outcome == 'ok' and len(payload) == 1, 'invalid successful literal')
            wrapper = next(w for w in plan['wrappers'] if w['entry'] == row['entry'])
            require(type(payload[0]) is (bool if wrapper['api']['result'] == 'BitRead' else int), 'Bool/int literal confusion')
            same(public, dict(ok=True, words=[1, int(payload[0])]), 'public literal does not encode its authored named outcome')
    return result


def units(plan, behavior):
    rows = literals(plan); originals = unique(behavior['cases'], lambda row: row['id'], 'original host input')
    require(len(plan['wrappers']) == 6, 'wrong wrapper count')
    result = []
    for style in ('inline', 'shared'):
        for wrapper in plan['wrappers']:
            roles, roots, _ = observer._roles(wrapper)
            offered = [dict(id=row['id'], words=deepcopy(row['words']),
                            **{name: deepcopy(originals[row['input']][name]) for name, _ in roots})
                       for row in rows.values() if row['entry'] == wrapper['entry']]
            observer.render_observer(wrapper, offered)  # Validate input shape only, never answers.
            result.append(dict(id=style + '-' + wrapper['entry'], style=style, wrapper=deepcopy(wrapper), rows=offered))
    require(sum(len(item['rows']) for item in result) == 34, 'wrong accessor histories')
    return result


def reference_inputs(item):
    roles, _, _ = observer._roles(item['wrapper'])
    def value(row, name, kind):
        if kind == 'word': return dict(kind='word', value=row['words'][name])
        return rt.transport.host_order(row[name]) if kind == 'Order' else rt.transport.host_index(row[name])
    return [dict(id=row['id'], procedure=rt.SYMBOL, inputs=[value(row, name, kind) for name, kind in roles]) for row in item['rows']]


def reference_expected(item, plan):
    answers = literals(plan)
    return [dict(id=offered['id'], **deepcopy(answers[offered['id']]['public']), fault=None, allocations=0,
                 owners_created=0, owners_released=[], elements_held=0,
                 byte_regions=rt.transport.text_regions(offered['inputs'])) for offered in reference_inputs(item)]


def native_expected(row, plan):
    return dict(**deepcopy(literals(plan)[row['id']]['public']),
                allocations=dict(alloc=0, alloc_zeroed=0, realloc=0, dealloc=0), unchanged_input=True)


def expected_api(plan, old_plan, entry=None):
    wrappers = [w for w in plan['wrappers'] if entry is None or w['entry'] == entry]
    require(bool(wrappers), 'unknown selected wrapper API')
    sums = {w['api']['result'] for w in wrappers}; hosts = {name for w in wrappers for name in w['selected_hosts']}
    contract = dict(profile=plan['api_common']['profile'], module=plan['api_common']['module'], domains=deepcopy(plan['api_common']['domains']),
                    functions={w['entry']: deepcopy(w['api']) for w in wrappers},
                    sums={name: deepcopy(plan['api_common']['sums'][name]) for name in sorted(sums)},
                    hosts=[deepcopy(row) for row in old_plan['host_schema'] if row['name'] in hosts])
    fingerprint = hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    return dict(**contract, fingerprint=fingerprint)


def check_context(answer, plan, old_plan, source_object):
    for key, value in dict(profile='scalar-0-readonly-host', validation='surface-check-passed', module='host_accessor_wrappers',
                           revision=source_object, domains=plan['api_common']['domains'], sums=plan['api_common']['sums'], hosts=old_plan['host_schema']).items():
        same(answer[key], value, 'wrong wrapper context ' + key)
    wrappers = plan['wrappers']; functions = answer['functions']
    same(sorted(functions), sorted([w['entry'] for w in wrappers] + list(base.SIGNATURES)), 'context function closure changed')
    source = frozen(SOURCE)
    for wrapper in wrappers:
        entry, accessor = wrapper['entry'], wrapper['accessor']; roles, _, _ = observer._roles(wrapper)
        parameters = [[name, 'Count'] if kind == 'word' else [name, {'host': kind}, 'view'] for name, kind in roles]
        for name in (entry, accessor):
            same(functions[name]['parameters'], parameters, 'context changed ordered host/scalar roles')
            same(functions[name]['result'], wrapper['api']['result'], 'context changed named result')
        same(functions[accessor]['body'], 'Core binding', 'context hid provider boundary')
        start = source.index('pub ' + entry + '('); left = source.index('{', start); right = source.index('}', left) + 1
        same(functions[entry]['body'], source[left:right], 'context changed wrapper body')
        same(functions[entry]['calls'], [accessor], 'wrapper context hides its exact accessor')


def check_declaration(interface, item, old_plan):
    procedures = unique(interface['procedures'], lambda row: row['name'], 'checked accessor export')
    procedure = procedures[rt.SYMBOL]
    same([procedure[key] for key in ('params', 'keyParams', 'orderParams')], [[], [], []], 'generic accessor export')
    roles, _, _ = observer._roles(item['wrapper']); formals = procedure['formals']
    require(type(formals) is list and len({f['name'] for f in formals}) == len(formals), 'ambiguous Core formals')
    expected = [dict(ty={'kind': 'word'} if kind == 'word' else {'kind': 'host-record', 'name': kind}, entry=True, ok=True, err=True)
                for _, kind in roles] + [dict(ty={'kind': 'word'}, entry=False, ok=True, err=False)] * 2
    same([{key: formal[key] for key in ('ty', 'entry', 'ok', 'err')} for formal in formals], expected, 'wrong ordered host/scalar ABI or outputs')
    for index, formal in enumerate(formals):
        require(type(formal['name']) is str and formal['name'], 'invalid formal name')
        require(all(formal.get(key) is None for key in ('loanFrom', 'loanFromAny', 'pairedFrom')), 'unexpected export loan')
        if index < len(roles) and roles[index][1] != 'word':
            require(formal.get('valueInput') is True, 'host input lost retained val')
        # Ordinary Source scalar inputs are words. Their marker is not the
        # external provider's val contract, and shared lowering need not add it.
    rt.check_schema(interface, old_plan)


def check_snapshot(snapshot, old_plan, item=None, artifact=None):
    require(type(snapshot['version']) is int and snapshot['version'] == 1, 'wrong snapshot version')
    entry, sources = '$VIVE_ROOT/' + PROVIDER, base.source_closure()
    if item is None: base.check_provider(snapshot['interface'], old_plan)
    else:
        entry = '$RUN_ROOT/' + item['id'] + '/generated.vive'; sources = [[entry, artifact['core']], *sources]
        check_declaration(snapshot['interface'], item, old_plan)
        base.audit_bodies(frozen(SOURCE), frozen(PROVIDER), artifact['core'])
    same(snapshot['entry'], entry, 'wrong checked entry'); same(snapshot['sources'], sources, 'changed ordered Core closure')


def obligations(data, plan, old_plan, behavior):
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
    add('source-api-full', [tools['python'], '$VIVE_ROOT/surface/vive', 'api', source, *options], 'api')
    for wrapper in plan['wrappers']:
        add('source-api-' + wrapper['entry'], [tools['python'], '$VIVE_ROOT/surface/vive', 'api', source, '--entry', wrapper['entry'], *options], 'api', entry=wrapper['entry'])
    expanded = [argument for w in plan['wrappers'][1:] for argument in ('--expand', w['entry'])]
    add('source-context', [tools['python'], '$VIVE_ROOT/surface/tools/context.py', source, '--entry', plan['wrappers'][0]['entry'],
                           *expanded, '--format', 'structured', *options], 'context')
    for item in units(plan, behavior):
        identity = item['id']; directory = '$RUN_ROOT/' + identity; generated = directory + '/generated.vive'
        add(identity + '-emit', [tools['python'], '$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', item['wrapper']['entry'],
            '--calls', item['style'], '--export-name', rt.SYMBOL, '--output', generated, '--map', directory + '/source-map.json', *options], 'emit', unit=item)
        add(identity + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', generated], 'admit', unit=item)
        add(identity + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', generated], 'snapshot', unit=item)
        add(identity + '-reference', [tools['lake'], 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', generated, directory + '/inputs.json'], 'reference', '$VIVE_ROOT/core', unit=item)
        add(identity + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', generated, rt.SYMBOL], 'export', '$VIVE_ROOT/core', unit=item)
        for mode, flags in rt.MODES.items():
            binary = directory + '/' + mode + '.bin'
            add(identity + '-' + mode + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'], *flags, '-Dwarnings', directory + '/observer.rs', '-o', binary], 'build', unit=item)
            for index, row in enumerate(item['rows']): add(identity + '-' + mode + '-' + row['id'], [binary, str(index)], 'native', unit=item, row=row)
    add('provider-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider')
    require(len(result) == COUNTS['commands'], 'changed accessor actor program')
    return result


def git_obligations(data):
    revision, build = data['source_revision'], data['core_tools_built_from']
    head = (['rev-parse', 'HEAD'], revision + '\n'); status = (['status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS], '')
    result = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
              (['diff', build, revision, '--', 'core'], ''), (['check-ignore', data['artifacts_relative']], data['artifacts_relative'] + '\n')]
    result.extend((['rev-parse', revision + ':' + path], data['source_objects'][path] + '\n') for path in DEPENDENCIES)
    result.extend((['show', freeze + ':' + path], frozen(path)) for path, freeze in FREEZES.items())
    for _ in range(COUNTS['commands']): result.extend([head, status, head, status])
    return [*result, head, status]


def validate_report(data, plan, old_plan, behavior):
    try: return _validate(data, plan, old_plan, behavior)
    except (KeyError, TypeError, IndexError, RuntimeError) as error: raise ValueError('malformed accessor receipt: ' + str(error)) from error


def _validate(data, plan, old_plan, behavior):
    same(data['status'], PASSED, 'incomplete accessor gate')
    for supplied, path in ((plan, PLAN), (old_plan, OLD_PLAN), (behavior, BEHAVIOR)): same(supplied, decode(frozen(path)), 'changed frozen packet')
    same(data['contracts'], dict(plan=plan, source_plan=old_plan, behavior=behavior), 'retained contracts changed')
    same(data['freezes'], [dict(path=path, revision=revision) for path, revision in FREEZES.items()], 'wrong freezes')
    same(data['coverage'], COUNTS, 'wrong accessor coverage'); same(data['separate_cohorts'], SEPARATE, 'overstated separate cohort')
    same(data['environment'], dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'), 'unqualified environment')
    same(data['initializers_before'], [dict(path=path, present=False) for path in INITIALIZERS], 'unreviewed initializer')
    same(data['initializers_after'], data['initializers_before'], 'initializer appeared')
    require(all(data[key] is True for key in ('source_execution', 'reference_execution', 'native_execution', 'artifacts_verified')), 'incomplete execution/artifact scope')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(data[key]) is str and re.fullmatch('[0-9a-f]{40}', data[key]) is not None, 'non-immutable pin')
        same(rt.git_read('rev-parse', '--verify', data[key] + '^{commit}').strip(), data[key], 'unknown source/tool pin')
    same(rt.git_read('diff', data['core_tools_built_from'], data['source_revision'], '--', 'core'), '', 'Core differs from actual build')
    relative = data['artifacts_relative']; path = Path(relative)
    require(type(relative) is str and not path.is_absolute() and path.as_posix() == relative and len(path.parts) > 1 and path.parts[0] == '.local' and '..' not in path.parts, 'invalid isolated artifacts')
    same(sorted(data['source_objects']), sorted(DEPENDENCIES), 'wrong dependencies')
    for path in DEPENDENCIES: same(rt.git_read('rev-parse', data['source_revision'] + ':' + path).strip(), data['source_objects'][path], 'wrong dependency object')
    protection = data['protection']; same(sorted(protection), sorted([SOURCE, PROVIDER, HOST]), 'wrong protected implementation')
    for path, state in protection.items():
        same({key: state[key] for key in ('kind', 'canonical', 'text')}, dict(kind='regular-file', canonical='$VIVE_ROOT/' + path, text=frozen(path)), 'changed implementation bytes/kind')
        require(type(state['mode']) is str and re.fullmatch('[0-7]{4}', state['mode']) is not None, 'invalid mode')
    tools = data['tools']; require(set(tools) == {'python', 'lake', 'rustc', 'target'} and all(type(value) is str and value for value in tools.values()), 'missing tool identities')
    require(re.fullmatch('[A-Za-z0-9_.-]+', tools['target']) is not None, 'invalid target')
    specs = obligations(data, plan, old_plan, behavior); records = unique(data['commands'], lambda row: row['label'], 'accessor actor')
    same(list(records), [s['label'] for s in specs], 'missing/duplicate/misordered actors')
    artifacts = unique(data['artifacts'], lambda row: row['id'], 'accessor artifact')
    same(list(artifacts), [item['id'] for item in units(plan, behavior)], 'wrong unit artifacts')
    for spec in specs:
        row = records[spec['label']]
        require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed actor cannot qualify')
        require(type(row.get('stdout')) is str and type(row.get('stderr')) is str and not row['stderr'], 'lost/unexpected streams')
        same(row['argv'], spec['argv'], 'wrong actor argv'); same(row['cwd'], spec['cwd'], 'wrong actor cwd')
        same(row['protected_before'], protection, 'changed implementation before actor'); same(row['protected_after'], protection, 'changed implementation after actor')
        text, kind = row['stdout'], spec['kind']; item = spec.get('unit'); artifact = artifacts[item['id']] if item else None
        if kind == 'lean': require(text.startswith('Lean (version '), 'missing Lean identity')
        elif kind == 'rust-version': require('host: ' + tools['target'] in text.splitlines(), 'wrong Rust host')
        elif kind == 'rust-cfg': require('target_pointer_width="64"' in text.splitlines(), '64-bit target required')
        elif kind == 'admit': require(text.startswith('checked '), 'missing actual Core admission')
        elif kind == 'provider': check_snapshot(decode(text), old_plan)
        elif kind == 'check': same(decode(text), dict(status='checked', profile='scalar-0-readonly-host', functions=12, core_admission='not-run'), 'wrong checked Source shape')
        elif kind == 'api': same(decode(text), expected_api(plan, old_plan, spec.get('entry')), 'wrong exact wrapper API/fingerprint')
        elif kind == 'context': check_context(decode(text), plan, old_plan, data['source_objects'][SOURCE])
        elif kind == 'emit':
            same(text, '', 'emission used stdout'); require(artifact['core'].strip() and artifact['map']['source'] == 'accessor-wrappers.vive' and artifact['map']['mappings'], 'missing emitted Core/map')
        elif kind == 'snapshot': same(decode(text), artifact['snapshot'], 'raw snapshot differs'); check_snapshot(artifact['snapshot'], old_plan, item, artifact)
        elif kind == 'reference':
            same(artifact['inputs'], reference_inputs(item), 'wrong selected-root/scalar tape'); same(decode(text), reference_expected(item, plan), 'wrong frozen Reference literals'); same(artifact['reference'], decode(text), 'raw Reference summary differs')
        elif kind == 'export':
            require(text.strip(), 'empty Rust export'); same(artifact['rust'], text, 'raw Rust differs'); same(artifact['observer'], observer.render_observer(item['wrapper'], item['rows']), 'changed trusted observer')
        elif kind == 'build': same(text, '', 'Rust build used stdout')
        elif kind == 'native': same(decode(text), native_expected(spec['row'], plan), 'wrong frozen native literals/input/allocation')
    same(decode(records['provider-before']['stdout']), decode(records['provider-after']['stdout']), 'provider changed')
    guards = git_obligations(data); require(len(data['git_commands']) == len(guards), 'missing guards')
    for index, (row, (argv, stdout)) in enumerate(zip(data['git_commands'], guards)):
        require(row['label'] == 'git-' + str(index) and type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed/misordered guard')
        same(row['argv'], ['git', *argv], 'wrong guard argv'); same(row['cwd'], '$VIVE_ROOT', 'wrong guard cwd'); same(row['stdout'], stdout, 'wrong guard output'); same(row['stderr'], '', 'lost Git stderr')
    same([row['path'] for row in data['cleanup']], [s['argv'][-1] for s in specs if s['kind'] == 'build'], 'wrong cleanup coverage')
    for row in data['cleanup']: require(row['removed'] is True and row['active_consumers'] == [] and type(row['recovered_allocated_bytes']) is int and row['recovered_allocated_bytes'] >= 0, 'unsafe/incomplete cleanup')
    same(data['recovered_allocated_bytes'], sum(row['recovered_allocated_bytes'] for row in data['cleanup']), 'wrong reclaimed bytes')
    return dict(wrappers=6, ordinary_literals=16, entry_boundaries=1, styles=2, Reference=34, native=68, builds=24, commands=167, separate_cohorts='unrun')
