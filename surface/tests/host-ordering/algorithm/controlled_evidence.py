"""Literal and receipt checks for the frozen 8+6 diagnostic providers.

Fixtures intentionally violate field-projection meaning. They test selected
Source guards, short circuits and ordinary errors, not production host honesty.
Input construction and allocation observers remain trusted infrastructure.
"""
from copy import deepcopy
from functools import lru_cache
import hashlib
from importlib import import_module
import json
from pathlib import Path, PurePosixPath
import posixpath
import re

base = import_module('surface.tests.host-ordering.algorithm.evidence')
accessors = import_module('surface.tests.host-ordering.algorithm.accessor_observer')
rt = base.rt
require, same, decode, unique = rt.require, rt.same, rt.decode, rt.unique
ROOT, CORE, BASE = base.ROOT, base.CORE, base.BASE
PLAN = BASE + 'controlled-source-plan.json'
SOURCE, WRAPPERS, PROVIDER, HOST = base.SOURCE, BASE + 'accessor-wrappers.vive', base.PROVIDER, base.HOST
OLD_PLAN, BEHAVIOR, CONTRACT = base.OLD_PLAN, base.BEHAVIOR, base.PLAN
WRAPPER_PLAN, OBSERVER = BASE + 'accessor-source-plan.json', BASE + 'accessor_observer.py'
FREEZES = {PLAN: 'd4a1f4cb11011ae44a72c6ca27b28fc623cf908f', CONTRACT: base.FREEZES[CONTRACT],
           BEHAVIOR: base.FREEZES[BEHAVIOR], PROVIDER: base.FREEZES[PROVIDER], HOST: base.FREEZES[HOST],
           OLD_PLAN: base.FREEZES[OLD_PLAN], SOURCE: base.FREEZES[SOURCE],
           WRAPPERS: '2d069a776f8e3a7a5f79813207676d929a9eeb8e',
           WRAPPER_PLAN: '8151c063337ddf4ce80d449cad6d1de76431e447', OBSERVER: '58bdb7894be37599bd344b6c4609cb01e726e2f3'}
DEPENDENCIES = ('core', 'surface/compiler', 'surface/tools', 'surface/vive',
    'surface/tests/cross_layer/processes.py', *FREEZES,
    'surface/tests/host-ordering/check_core.py', 'surface/tests/host-ordering/evidence.py',
    'surface/tests/host-ordering/run_native.py', 'surface/tests/host-ordering/run_source_runtime.py',
    'surface/tests/host-ordering/HostReference.lean', BASE + 'evidence.py', BASE + 'run_algorithm.py',
    BASE + 'controlled_evidence.py', BASE + 'run_controlled.py')
INITIALIZERS = base.INITIALIZERS
COUNTS = dict(commands=339, histories=14, constant_histories=8, ordinary_error_histories=6,
              source_checks=14, selected_apis=14, provider_fixtures=14, provider_admissions=28,
              provider_snapshots=28, core_units=28, core_admissions=28, unit_snapshots=28,
              Reference_observations=28, rust_exports=28, rust_builds=56, native_observations=56)
PASSED = 'passed-controlled8-and-ordinary-errors6'
SEPARATE = dict(role6='unrun', misuse='unrun')


from surface.tests.cross_layer.native_commands import interface_command

@lru_cache(maxsize=10)
def frozen(path):
    require(path in FREEZES, 'unreviewed controlled input')
    return rt.git_read('show', FREEZES[path] + ':' + path)


def contracts():
    return [decode(frozen(path)) for path in (PLAN, OLD_PLAN, BEHAVIOR)]


def histories(plan):
    rows = unique(plan['histories'], lambda row: row['id'], 'controlled history')
    require(len(rows) == 14, 'wrong controlled history count')
    contract = decode(frozen(CONTRACT))['controlled_provider_cases']
    same([dict(id=r['id'], expected=r['source']) for r in list(rows.values())[:8]],
         [dict(id=r['id'], expected=r['expected']) for r in contract['cases']], 'changed earlier eight answers')
    family = contract['ordinary_error_family']
    same([r['accessor'] for r in list(rows.values())[8:]], family['one_separate_case_per_accessor'], 'changed error family')
    for index, row in enumerate(rows.values()):
        require(row['accessor'] in base.SIGNATURES, 'unknown substituted procedure')
        public = row['public']; require(type(public['ok']) is bool and type(public['words']) is list and
            all(type(value) is int and 0 <= value < 2**64 for value in public['words']), 'malformed public word literal')
        source = row['source']; outcome, payload = source['outcome'], source['payload']
        if index >= 8:
            same(source, dict(outcome='err', payload=[0]), 'ordinary error became trap/Ok')
            same(row['replacement_body'], '  return err\n', 'ordinary error initializes fresh output')
        if outcome == 'domain-trap': same(public, dict(ok=False, words=[]), 'trap was published normally'); same(payload, [], 'trap has payload')
        else:
            require(outcome in ('ok', 'err') and len(payload) == 1 and type(payload[0]) is int, 'invalid named scalar outcome')
            same(public, dict(ok=True, words=[0 if outcome == 'err' else 1, payload[0]]), 'wrong declaration-order tag/payload')
        same(row['cohort'], 'count_wrapper' if index == 0 else 'algorithm', 'wrong Source subject')
    return rows


def artifact_relative(value):
    require(type(value) is str, 'missing artifact-relative path')
    path = PurePosixPath(value)
    require(not path.is_absolute() and path.as_posix() == value and len(path.parts) > 1 and path.parts[0] == '.local' and
            all(re.fullmatch('[A-Za-z0-9_.-]+', part) and part not in ('.', '..') for part in path.parts), 'unsafe Core fixture location')
    return path


def provider_fixture(row, relative):
    """Exactly one body substitution and one separately recorded import rebase."""
    directory = artifact_relative(relative) / row['id']; original = frozen(PROVIDER)
    matches = list(re.finditer(r'^proc (\w+) in [^\n]+\n(.*?)^end\n', original, re.M | re.S))
    same([m.group(1) for m in matches], list(base.SIGNATURES), 'changed provider procedure boundaries')
    selected = [m for m in matches if m.group(1) == row['accessor']]
    require(len(selected) == 1, 'ambiguous body substitution'); match = selected[0]
    left, right = match.span(2); replacement = row['replacement_body']
    require(re.fullmatch(r'  (?:set result (?:4294967295|4294967296|2)\n  return ok|return err)\n', replacement) is not None, 'unsupported diagnostic body')
    body_changed = original[:left] + replacement + original[right:]
    imports = re.findall(r'^import (\S+)\n', original, re.M)
    same(imports, ['../../../../core/bench/defradb-ordering/host.vive'], 'changed original provider import')
    target = posixpath.relpath(HOST, directory.as_posix())
    same(posixpath.normpath(posixpath.join(directory.as_posix(), target)), HOST, 'fixture import retargeted')
    old_line, new_line = 'import ' + imports[0] + '\n', 'import ' + target + '\n'
    require(body_changed.count(old_line) == 1, 'ambiguous original import')
    text = body_changed.replace(old_line, new_line, 1)
    before = [m.group(0).split('\n', 1)[0] for m in matches]
    after = re.findall(r'^proc [^\n]+', text, re.M); same(after, before, 'fixture changed a provider header')
    mutation = dict(accessor=row['accessor'], header=before[list(base.SIGNATURES).index(row['accessor'])],
                    original_body=match.group(2), replacement_body=replacement,
                    original_import=imports[0], relative_import=target, target='$VIVE_ROOT/' + HOST)
    return dict(id=row['id'], path='$RUN_ROOT/' + row['id'] + '/provider.vive', text=text, mutation=mutation)


def source_path(row):
    return WRAPPERS if row['cohort'] == 'count_wrapper' else SOURCE


def units(plan, behavior):
    inputs = unique(behavior['cases'], lambda row: row['id'], 'original host history'); result = []
    for row in histories(plan).values():
        cohort = plan['cohorts'][row['cohort']]; root_kinds = [param[1]['host'] for param in cohort['api']['parameters']]
        root_names = [param[0] for param in cohort['api']['parameters']]
        offered = dict(id=row['id'], **{name: deepcopy(inputs[row['input']][name]) for name in root_names})
        for style in ('inline', 'shared'):
            result.append(dict(id=row['id'] + '-' + style, style=style, history=row['id'], cohort=row['cohort'],
                module=cohort['module'], entry=cohort['entry'], result=cohort['api']['result'], outputs=2,
                input_records=root_kinds, input_names=root_names, rows=[deepcopy(offered)]))
    return result


def reference_inputs(item):
    def host(row, name, kind): return rt.transport.host_order(row[name]) if kind == 'Order' else rt.transport.host_index(row[name])
    return [dict(id=row['id'], procedure=rt.SYMBOL, inputs=[host(row, name, kind) for name, kind in zip(item['input_names'], item['input_records'])]) for row in item['rows']]


def reference_expected(item, plan):
    answers = histories(plan)
    return [dict(id=offered['id'], **deepcopy(answers[offered['id']]['public']), fault=None, allocations=0,
                 owners_created=0, owners_released=[], elements_held=0,
                 byte_regions=rt.transport.text_regions(offered['inputs'])) for offered in reference_inputs(item)]


def native_expected(row, plan):
    return dict(**deepcopy(histories(plan)[row['id']]['public']),
                allocations=dict(alloc=0, alloc_zeroed=0, realloc=0, dealloc=0), unchanged_input=True)


def render_observer(item):
    if item['cohort'] == 'algorithm': return rt.render_observer(item)
    wrapper = next(w for w in decode(frozen(WRAPPER_PLAN))['wrappers'] if w['entry'] == 'read_order_count')
    return accessors.render_observer(wrapper, [dict(**row, words={}) for row in item['rows']])


def expected_api(row, plan, old_plan):
    cohort = plan['cohorts'][row['cohort']]
    contract = dict(profile=cohort['profile'], module=cohort['module'], domains=deepcopy(cohort['selected_domains']),
                    functions={cohort['entry']: deepcopy(cohort['api'])}, sums=deepcopy(cohort['selected_sums']),
                    hosts=[deepcopy(schema) for schema in old_plan['host_schema'] if schema['name'] in cohort['selected_hosts']])
    fingerprint = hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    return dict(**contract, fingerprint=fingerprint)


def check_snapshot(snapshot, old_plan, fixture, item=None, artifact=None):
    require(type(snapshot['version']) is int and snapshot['version'] == 1, 'wrong checked snapshot version')
    entry, sources = fixture['path'], [[fixture['path'], fixture['text']], ['$VIVE_ROOT/' + HOST, frozen(HOST)]]
    if item is None: base.check_provider(snapshot['interface'], old_plan)
    else:
        entry = '$RUN_ROOT/' + item['id'] + '/generated.vive'; sources = [[entry, artifact['core']], *sources]
        rt.check_declaration(snapshot['interface'], item, old_plan)
        base.audit_bodies(frozen(source_path(dict(cohort=item['cohort']))), fixture['text'], artifact['core'])
    same(snapshot['entry'], entry, 'wrong checked entry'); same(snapshot['sources'], sources, 'changed fixture/host ordered closure')


def obligations(data, plan, old_plan, behavior):
    tools = data['tools']; result = []; all_units = units(plan, behavior)
    def add(label, argv, kind, cwd='$VIVE_ROOT', **facts):
        argv = interface_command(argv, native=data.get('native_backend') == 'c')
        result.append(dict(label=label, argv=argv, kind=kind, cwd=cwd, **facts))
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'lean', '$VIVE_ROOT/core')
    add('rustc-version', [tools['rustc'], '-vV'], 'rust-version')
    add('rustc-target-cfg', [tools['rustc'], '--print', 'cfg', '--target', tools['target']], 'rust-cfg')
    for row in histories(plan).values():
        identity = row['id']; fixture = '$RUN_ROOT/' + identity + '/provider.vive'; source = '$VIVE_ROOT/' + source_path(row)
        options = ['--core-library', fixture, '--core-query', 'compiled', '--lake', tools['lake']]
        add(identity + '-provider-admit-before', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', fixture], 'admit', history=row)
        add(identity + '-provider-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', fixture], 'provider', history=row)
        add(identity + '-source-check', [tools['python'], '$VIVE_ROOT/surface/vive', 'check', source, *options], 'check', history=row)
        add(identity + '-source-api', [tools['python'], '$VIVE_ROOT/surface/vive', 'api', source, '--entry', plan['cohorts'][row['cohort']]['entry'], *options], 'api', history=row)
        for item in [item for item in all_units if item['history'] == identity]:
            unit = item['id']; directory = '$RUN_ROOT/' + unit; generated = directory + '/generated.vive'
            add(unit + '-emit', [tools['python'], '$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', item['entry'], '--calls', item['style'],
                '--export-name', rt.SYMBOL, '--output', generated, '--map', directory + '/source-map.json', *options], 'emit', history=row, unit=item)
            add(unit + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', generated], 'admit', history=row, unit=item)
            add(unit + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', generated], 'snapshot', history=row, unit=item)
            add(unit + '-reference', [tools['lake'], 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', generated, directory + '/inputs.json'], 'reference', '$VIVE_ROOT/core', history=row, unit=item)
            add(unit + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', generated, rt.SYMBOL], 'export', '$VIVE_ROOT/core', history=row, unit=item)
            for mode, flags in rt.MODES.items():
                binary = directory + '/' + mode + '.bin'
                add(unit + '-' + mode + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'], *flags, '-Dwarnings', directory + '/observer.rs', '-o', binary], 'build', history=row, unit=item)
                add(unit + '-' + mode + '-' + identity, [binary, '0'], 'native', history=row, unit=item)
        add(identity + '-provider-admit-after', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', fixture], 'admit', history=row)
        add(identity + '-provider-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', fixture], 'provider', history=row)
    require(len(result) == COUNTS['commands'], 'changed controlled actor program')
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
    except (KeyError, TypeError, IndexError, RuntimeError) as error: raise ValueError('malformed controlled receipt: ' + str(error)) from error


def _validate(data, plan, old_plan, behavior):
    same(data['status'], PASSED, 'incomplete controlled gate')
    for supplied, path in ((plan, PLAN), (old_plan, OLD_PLAN), (behavior, BEHAVIOR)): same(supplied, decode(frozen(path)), 'changed frozen packet')
    same(data['contracts'], dict(plan=plan, source_plan=old_plan, behavior=behavior), 'retained contracts changed')
    same(data['freezes'], [dict(path=path, revision=revision) for path, revision in FREEZES.items()], 'wrong freezes')
    same(data['coverage'], COUNTS, 'wrong controlled coverage'); same(data['separate_cohorts'], SEPARATE, 'overstated separate cohort')
    same(data['environment'], dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'), 'unqualified environment')
    same(data['initializers_before'], [dict(path=path, present=False) for path in INITIALIZERS], 'unreviewed initializer')
    same(data['initializers_after'], data['initializers_before'], 'initializer appeared')
    require(all(data[key] is True for key in ('source_execution', 'reference_execution', 'native_execution', 'artifacts_verified')), 'incomplete execution/artifact scope')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(data[key]) is str and re.fullmatch('[0-9a-f]{40}', data[key]) is not None, 'non-immutable pin')
        same(rt.git_read('rev-parse', '--verify', data[key] + '^{commit}').strip(), data[key], 'unknown source/tool pin')
    same(rt.git_read('diff', data['core_tools_built_from'], data['source_revision'], '--', 'core'), '', 'Core differs from actual build')
    artifact_relative(data['artifacts_relative'])
    same(sorted(data['source_objects']), sorted(DEPENDENCIES), 'wrong dependencies')
    for path in DEPENDENCIES: same(rt.git_read('rev-parse', data['source_revision'] + ':' + path).strip(), data['source_objects'][path], 'wrong dependency object')
    fixtures = unique(data['fixtures'], lambda row: row['id'], 'substituted provider')
    same(list(fixtures), list(histories(plan)), 'wrong fixture cohort/order')
    for row in histories(plan).values(): same(fixtures[row['id']], provider_fixture(row, data['artifacts_relative']), 'fixture is not exactly import+body substitution')
    protection = data['protection']; expected_paths = [SOURCE, WRAPPERS, PROVIDER, HOST, *[f['path'] for f in fixtures.values()]]
    same(sorted(protection), sorted(expected_paths), 'wrong implementation/fixture protection')
    for path, state in protection.items():
        text = fixtures[path.split('/')[-2]]['text'] if path.startswith('$RUN_ROOT/') else frozen(path)
        canonical = path if path.startswith('$RUN_ROOT/') else '$VIVE_ROOT/' + path
        same({key: state[key] for key in ('kind', 'canonical', 'text')}, dict(kind='regular-file', canonical=canonical, text=text), 'changed protected bytes/kind')
        require(type(state['mode']) is str and re.fullmatch('[0-7]{4}', state['mode']) is not None, 'invalid protected mode')
    tools = data['tools']; require(set(tools) == {'python', 'lake', 'rustc', 'target'} and all(type(value) is str and value for value in tools.values()), 'missing tool identities')
    require(re.fullmatch('[A-Za-z0-9_.-]+', tools['target']) is not None, 'invalid target')
    specs = obligations(data, plan, old_plan, behavior); records = unique(data['commands'], lambda row: row['label'], 'controlled actor')
    same(list(records), [spec['label'] for spec in specs], 'missing/duplicate/misordered actors')
    artifacts = unique(data['artifacts'], lambda row: row['id'], 'controlled artifact')
    same(list(artifacts), [item['id'] for item in units(plan, behavior)], 'wrong unit artifacts')
    for spec in specs:
        row = records[spec['label']]
        require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed actor cannot qualify')
        require(type(row.get('stdout')) is str and type(row.get('stderr')) is str and not row['stderr'], 'lost/unexpected streams')
        same(row['argv'], spec['argv'], 'wrong actor argv'); same(row['cwd'], spec['cwd'], 'wrong actor cwd')
        same(row['protected_before'], protection, 'changed implementation before actor'); same(row['protected_after'], protection, 'changed implementation after actor')
        text, kind = row['stdout'], spec['kind']; item = spec.get('unit'); artifact = artifacts[item['id']] if item else None
        history = spec.get('history'); fixture = fixtures[history['id']] if history else None
        if kind == 'lean': require(text.startswith('Lean (version '), 'missing Lean identity')
        elif kind == 'rust-version': require('host: ' + tools['target'] in text.splitlines(), 'wrong Rust host')
        elif kind == 'rust-cfg': require('target_pointer_width="64"' in text.splitlines(), '64-bit target required')
        elif kind == 'admit': require(text.startswith('checked '), 'missing actual Core admission')
        elif kind == 'provider': check_snapshot(decode(text), old_plan, fixture)
        elif kind == 'check': same(decode(text), dict(status='checked', profile='scalar-0-readonly-host', functions=12 if history['cohort'] == 'count_wrapper' else 7, core_admission='not-run'), 'wrong checked Source subject')
        elif kind == 'api': same(decode(text), expected_api(history, plan, old_plan), 'wrong exact selected API/fingerprint')
        elif kind == 'emit':
            same(text, '', 'emission used stdout'); require(artifact['core'].strip() and artifact['map']['source'] == Path(source_path(history)).name and artifact['map']['mappings'], 'missing emitted Core/map')
        elif kind == 'snapshot': same(decode(text), artifact['snapshot'], 'raw snapshot differs'); check_snapshot(artifact['snapshot'], old_plan, fixture, item, artifact)
        elif kind == 'reference':
            same(artifact['inputs'], reference_inputs(item), 'wrong selected-root tape'); same(decode(text), reference_expected(item, plan), 'wrong frozen Reference literals'); same(artifact['reference'], decode(text), 'raw Reference summary differs')
        elif kind == 'export': require(text.strip(), 'empty Rust export'); same(artifact['rust'], text, 'raw Rust differs'); same(artifact['observer'], render_observer(item), 'changed trusted observer')
        elif kind == 'build': same(text, '', 'Rust build used stdout')
        elif kind == 'native': same(decode(text), native_expected(history, plan), 'wrong frozen native literals/input/allocation')
    for identity in histories(plan): same(decode(records[identity + '-provider-before']['stdout']), decode(records[identity + '-provider-after']['stdout']), 'provider changed during history')
    guards = git_obligations(data); require(len(data['git_commands']) == len(guards), 'missing guards')
    for index, (row, (argv, stdout)) in enumerate(zip(data['git_commands'], guards)):
        require(row['label'] == 'git-' + str(index) and type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed/misordered guard')
        same(row['argv'], ['git', *argv], 'wrong guard argv'); same(row['cwd'], '$VIVE_ROOT', 'wrong guard cwd'); same(row['stdout'], stdout, 'wrong guard output'); same(row['stderr'], '', 'lost Git stderr')
    same([row['path'] for row in data['cleanup']], [spec['argv'][-1] for spec in specs if spec['kind'] == 'build'], 'wrong cleanup coverage')
    for row in data['cleanup']: require(row['removed'] is True and row['active_consumers'] == [] and type(row['recovered_allocated_bytes']) is int and row['recovered_allocated_bytes'] >= 0, 'unsafe/incomplete cleanup')
    same(data['recovered_allocated_bytes'], sum(row['recovered_allocated_bytes'] for row in data['cleanup']), 'wrong reclaimed bytes')
    return dict(histories=14, constant_histories=8, ordinary_errors=6, styles=2, Reference=28, native=56, builds=56, commands=339, separate_cohorts='unrun')
