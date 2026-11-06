#!/usr/bin/env python3
"""Qualify the frozen projection catalogue literals; no cost/whole-language claim."""
import argparse
from copy import deepcopy
from functools import lru_cache
import hashlib
from importlib import import_module
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
import re
import shutil
import stat
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

c = import_module('surface.tests.host-ordering.algorithm.controlled_evidence')
rt, base = c.rt, c.base
journal_api = import_module('surface.tests.host-ordering.algorithm.run_controlled')
retirement = import_module('surface.tests.host-ordering.algorithm.run_comparison')
support = import_module('surface.tests.host-ordering.algorithm.run_algorithm')
native, transport = rt.native, rt.transport
require, same, unique = rt.require, rt.same, rt.unique
decode = journal_api._journal_decode
HERE = 'surface/tests/projection-catalog/'
PIN = '9bdabd7ed6c9713dd8d4bb913df891afc35eacac'
FREEZES = {HERE + name: PIN for name in ('CONTRACT.md', 'cases.json', 'program.vive', 'rejections.json')}
FREEZES.update(c.FREEZES)
DEPENDENCIES = tuple(dict.fromkeys(('core', 'surface/compiler', 'surface/tools', 'surface/vive',
    'surface/tests/cross_layer/processes.py', 'surface/tests/host-ordering/HostReference.lean',
    'surface/tests/host-ordering/check_core.py', 'surface/tests/host-ordering/evidence.py',
    'surface/tests/host-ordering/run_native.py', 'surface/tests/host-ordering/run_source_runtime.py',
    c.BASE + 'evidence.py', c.BASE + 'controlled_evidence.py', c.BASE + 'accessor_observer.py',
    c.BASE + 'run_controlled.py', c.BASE + 'run_algorithm.py', c.BASE + 'run_comparison.py',
    c.BASE + 'comparison_evidence.py', HERE + 'runtime.py', *FREEZES)))
INITIALIZERS = (*base.INITIALIZERS, HERE + '__init__.py')
FILES = ('generated.vive', 'source-map.json', 'inputs.json', 'generated.rs', 'observer.rs')
PASSED = 'passed-projection-catalog13-and-explicit-control'
COUNTS = dict(commands=373, provider_groups=7, source_contexts=14, source_checks=14,
    full_APIs=14, selected_APIs=14, provider_admissions=14, provider_snapshots=14,
    core_units=28, core_admissions=28, unit_snapshots=28, Reference_processes=28,
    Reference_observations=52, rust_exports=28, rust_builds=56, native_observations=104)
SEPARATE = dict(admission='separate-compiler-tests', metadata='synthetic-consumer-controls',
                freshness='unrun-here', call_traces='not-instrumented', tokenization='not-run')


from surface.tests.cross_layer.native_commands import interface_command

@lru_cache(maxsize=32)
def frozen(path):
    require(path in FREEZES, 'unregistered projection input')
    return rt.git_read('show', FREEZES[path] + ':' + path)


def contracts():
    result = dict(packet=decode(frozen(HERE + 'cases.json')), source_plan=decode(frozen(c.OLD_PLAN)),
                  behavior=decode(frozen(c.BEHAVIOR)), controlled=decode(frozen(c.PLAN)))
    packet = result['packet']
    require(len(packet['cases']) == 13, 'changed literal cohort')
    same([row['id'] for row in packet['treatments']], ['catalog', 'explicit-prototypes'], 'changed treatments')
    same(packet['treatments'][0]['files'], {'source.vive': frozen(HERE + 'program.vive')}, 'changed catalogue source')
    for row in packet['cases']:
        require(type(row['mode']) is int and 0 <= row['mode'] <= 3, 'bad literal selector')
        answer = row['expected']
        require(type(answer['ok']) is bool and answer['fault'] is None and type(answer['words']) is list
            and all(type(word) is int and 0 <= word < 2**64 for word in answer['words']), 'bad literal answer')
        require(len(answer['words']) == (2 if answer['ok'] else 0), 'wrong literal public width')
    require(len(groups(result)) == 7 and len(units(result)) == 28
        and sum(len(unit['rows']) for unit in units(result)) == 52, 'changed grouping')
    return result


def groups(f):
    return list(dict.fromkeys(row['provider_history'] or 'original' for row in f['packet']['cases']))


def units(f):
    inputs = unique(f['behavior']['cases'], lambda row: row['id'], 'frozen host input')
    return [dict(id=group + '-' + treatment['id'] + '-' + style, group=group,
        treatment=treatment['id'], style=style, rows=[dict(deepcopy(row),
            order=deepcopy(inputs[row['input']]['order']), index=deepcopy(inputs[row['input']]['index']))
            for row in f['packet']['cases'] if (row['provider_history'] or 'original') == group])
        for group in groups(f) for treatment in f['packet']['treatments'] for style in rt.STYLES]


def fixtures(f, relative):
    c.artifact_relative(relative)
    histories = unique(f['controlled']['histories'], lambda row: row['id'], 'controlled history')
    rows = []
    for group in groups(f):
        if group == 'original':
            original = frozen(c.PROVIDER)
            target = posixpath.relpath(c.HOST, relative + '/original')
            old = 'import ../../../../core/bench/defradb-ordering/host.vive\n'
            require(original.count(old) == 1, 'changed provider import')
            rows.append(dict(id=group, path='$RUN_ROOT/original/provider.vive',
                text=original.replace(old, 'import ' + target + '\n', 1), mutation=None))
        else:
            rows.append(c.provider_fixture(histories[group], relative))
    return rows


def source_files(f):
    return [dict(treatment=row['id'], files=[dict(logical=name,
        canonical='$RUN_ROOT/sources/' + row['id'] + '/' + name, kind='regular-file', mode='0644', text=text)
        for name, text in row['files'].items()]) for row in f['packet']['treatments']]


def protection(f, relative):
    result = {'$VIVE_ROOT/' + path: dict(kind='regular-file', canonical='$VIVE_ROOT/' + path,
        mode='0644', text=frozen(path)) for path in (c.PROVIDER, c.HOST)}
    for treatment in source_files(f):
        result.update({row['canonical']: {k: row[k] for k in ('kind', 'canonical', 'mode', 'text')} for row in treatment['files']})
    result.update({row['path']: dict(kind='regular-file', canonical=row['path'], mode='0644', text=row['text'])
                   for row in fixtures(f, relative)})
    return result


def expected_api(f):
    authored = f['packet']['public_contract']
    contract = {key: deepcopy(authored[key]) for key in ('profile', 'module', 'domains', 'sums', 'functions')}
    contract['hosts'] = deepcopy(f['source_plan']['host_schema'])
    return dict(**contract, fingerprint=hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest())


def reference_inputs(item):
    return [dict(id=row['id'], procedure=rt.SYMBOL, inputs=[dict(kind='word', value=row['mode']),
        transport.host_order(row['order']), transport.host_index(row['index'])]) for row in item['rows']]


def reference_expected(item):
    return [dict(id=row['id'], **deepcopy(row['expected']), allocations=0, owners_created=0,
        owners_released=[], elements_held=0, byte_regions=transport.text_regions(offered['inputs']))
        for row, offered in zip(item['rows'], reference_inputs(item))]


def native_expected(row):
    return dict(ok=row['expected']['ok'], words=deepcopy(row['expected']['words']),
        allocations=dict(alloc=0, alloc_zeroed=0, realloc=0, dealloc=0), unchanged_input=True)


def render_observer(item):
    """Authored word/host ABI with input constructors; never render answers."""
    replacements = dict(INPUT_TYPE='(u64,Order,Index)',
        INPUT_ROWS='\n'.join('        ' + str(i) + ' => (' + str(row['mode']) + 'u64,' +
            native.rust_order(row['order']) + ',' + native.rust_index(row['index']) + '),'
            for i, row in enumerate(item['rows'])), ROW_COUNT=str(len(item['rows'])),
        CARRIER='Option<(u64,u64)>', ARGUMENT_TYPES="u64,&'call Order,&'call Index",
        PARAMETER_DECLARATIONS="mode: u64,order: &'call Order,index: &'call Index", PARAMETER_NAMES='mode,order,index',
        SETUP='    let (mode,order,index) = input(selected);\n    let before_mode = mode;\n    let before_order = order.clone();\n    let before_index = index.clone();',
        ARGUMENTS='std::hint::black_box(mode),std::hint::black_box(&order),std::hint::black_box(&index)',
        UNCHANGED='mode==before_mode && order==before_order && index==before_index',
        INDEX_BINDING=c.accessors.INDEX_BINDING,
        PUBLISH='''    match result {
        Some((tag,value)) => publish(true,Some(tag),Some(value),counts,unchanged),
        None => publish(false,None,None,counts,unchanged),
    }''')
    text = native.RUST_OBSERVER
    for key, value in replacements.items(): text = text.replace('@' + key + '@', value)
    require('@' not in text, 'unexpanded observer')
    return text


def check_declaration(interface, f):
    procedures = unique(interface['procedures'], lambda row: row['name'], 'checked procedure')
    entry = procedures[rt.SYMBOL]
    same([entry[key] for key in ('params', 'keyParams', 'orderParams')], [[], [], []], 'generic export')
    wanted = [dict(ty={'kind': 'word'}, entry=True, ok=True, err=True)]
    wanted += [dict(ty={'kind': 'host-record', 'name': name}, entry=True, ok=True, err=True) for name in ('Order', 'Index')]
    wanted += [dict(ty={'kind': 'word'}, entry=False, ok=True, err=False)] * 2
    formals = entry['formals']
    same([{key: row[key] for key in ('ty', 'entry', 'ok', 'err')} for row in formals], wanted, 'wrong independently authored export ABI')
    require(len({row['name'] for row in formals}) == 5 and all(type(row['name']) is str and row['name'] for row in formals), 'ambiguous formal name')
    require(all(row.get('valueInput') is True for row in formals[1:3]), 'host inputs lost val')
    require(all(row.get('valueInput') is None or row.get('valueInput') is False
                for row in formals[3:]), 'fresh output became a value input')
    require(all(row.get(key) is None for row in formals for key in ('loanFrom', 'loanFromAny', 'pairedFrom')), 'export loan')
    rt.check_schema(interface, f['source_plan'])


def obligations(report, f):
    tools = report['tools']; result = []
    def add(label, argv, kind, cwd='$VIVE_ROOT', **facts):
        argv = interface_command(argv, native=report.get('native_backend') == 'c')
        result.append(dict(label=label, argv=argv, kind=kind, cwd=cwd,
            timeout=300 if kind == 'build' else 30 if kind in ('lean', 'rust-version', 'rust-cfg', 'native') else 180, **facts))
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'lean', '$VIVE_ROOT/core')
    add('rustc-version', [tools['rustc'], '-vV'], 'rust-version')
    add('rustc-target-cfg', [tools['rustc'], '--print', 'cfg', '--target', tools['target']], 'rust-cfg')
    for fixture in fixtures(f, report['artifacts_relative']):
        group = fixture['id']; provider = fixture['path']
        options = ['--core-library', provider, '--core-query', 'compiled', '--lake', tools['lake']]
        add(group + '-provider-admit-before', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit')
        add(group + '-provider-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider', fixture=fixture)
        for treatment in f['packet']['treatments']:
            identity = group + '-' + treatment['id']; source = '$RUN_ROOT/sources/' + treatment['id'] + '/source.vive'
            add(identity + '-check', [tools['python'], '$VIVE_ROOT/surface/vive', 'check', source, *options], 'check')
            add(identity + '-full-api', [tools['python'], '$VIVE_ROOT/surface/vive', 'api', source, *options], 'api')
            add(identity + '-selected-api', [tools['python'], '$VIVE_ROOT/surface/vive', 'api', source, '--entry', 'run', *options], 'api')
            for item in [u for u in units(f) if u['group'] == group and u['treatment'] == treatment['id']]:
                unit = item['id']; directory = '$RUN_ROOT/' + unit; generated = directory + '/generated.vive'
                add(unit + '-emit', [tools['python'], '$VIVE_ROOT/surface/vive', 'emit-core-export', source, '--entry', 'run',
                    '--calls', item['style'], '--export-name', rt.SYMBOL, '--output', generated, '--map', directory + '/source-map.json', *options], 'emit', unit=item)
                add(unit + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', generated], 'admit', unit=item)
                add(unit + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', generated], 'snapshot', unit=item, fixture=fixture)
                add(unit + '-reference', [tools['lake'], 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', generated, directory + '/inputs.json'], 'reference', '$VIVE_ROOT/core', unit=item)
                add(unit + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', generated, rt.SYMBOL], 'export', '$VIVE_ROOT/core', unit=item)
                for mode, flags in rt.MODES.items():
                    binary = directory + '/' + mode + '.bin'
                    add(unit + '-' + mode + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'], *flags, '-Dwarnings', directory + '/observer.rs', '-o', binary], 'build', unit=item)
                    for index, row in enumerate(item['rows']):
                        add(unit + '-' + mode + '-' + row['id'], [binary, str(index)], 'native', unit=item, row=row, retire_after=index == len(item['rows']) - 1)
        add(group + '-provider-admit-after', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit')
        add(group + '-provider-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'provider', fixture=fixture)
    require(len(result) == COUNTS['commands'], 'changed exact actor count')
    return result


def snapshot(value, f, fixture, item=None, artifact=None):
    require(type(value.get('version')) is int and value['version'] == 1, 'snapshot version')
    entry = fixture['path']; sources = [[entry, fixture['text']], ['$VIVE_ROOT/' + c.HOST, frozen(c.HOST)]]
    interface = value['interface']
    same(sorted(row['name'] for row in interface['nominals']),
         sorted(row['name'] for row in f['source_plan']['host_schema']), 'changed complete host set')
    if item is not None:
        entry = '$RUN_ROOT/' + item['id'] + '/generated.vive'; sources.insert(0, [entry, artifact['core']])
        check_declaration(interface, f)
        local = set(re.findall(r'^(?:private )?proc (\S+) in ', artifact['core'], re.M))
        require(set(row['name'] for row in interface['procedures']) <=
                local | set(base.SIGNATURES) | {'ordering_host'}, 'unexpected checked procedure')
        provider = deepcopy(interface); provider['procedures'] = [p for p in interface['procedures'] if p['name'] not in local]
        base.check_provider(provider, f['source_plan'])
        source = next(row for row in f['packet']['treatments'] if row['id'] == item['treatment'])['files']['source.vive']
        base.audit_bodies(source, fixture['text'], artifact['core'])
        imports = re.findall(r'^import (\S+)$', artifact['core'], re.M)
        require(len(imports) == 1 and not PurePosixPath(imports[0]).is_absolute(), 'bad generated import')
        same(posixpath.normpath(posixpath.join(item['id'], imports[0])), fixture['id'] + '/provider.vive', 'generated import retargeted')
    else: base.check_provider(interface, f['source_plan'])
    same(value['entry'], entry, 'wrong snapshot entry'); same(value['sources'], sources, 'wrong complete Core closure')


def validate_actor(spec, row, artifact, report, f):
    require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed/incomplete actor')
    require(type(row.get('stdout')) is str and type(row.get('stderr')) is str and not row['stderr'], 'lost/unexpected streams')
    for key in ('label', 'argv', 'cwd'): same(row[key], spec[key], 'wrong actor ' + key)
    same(row['protected_before'], report['protection'], 'changed pre-actor protection')
    same(row['protected_after'], report['protection'], 'changed post-actor protection')
    text, kind = row['stdout'], spec['kind']
    if kind == 'lean': require(text.startswith('Lean (version '), 'missing Lean identity')
    elif kind == 'rust-version':
        hosts = [line[6:] for line in text.splitlines() if line.startswith('host: ')]
        require(text.startswith('rustc ') and len(hosts) == 1, 'missing Rust host')
        if report['tools']['target'] != 'pending': same(hosts, [report['tools']['target']], 'Rust target mismatch')
    elif kind == 'rust-cfg': require('target_pointer_width="64"' in text.splitlines() and 'target_os="linux"' in text.splitlines(), 'unsupported observer target')
    elif kind == 'admit': require(text.startswith('checked '), 'missing Core admission')
    elif kind == 'provider': snapshot(decode(text), f, spec['fixture'])
    elif kind == 'check': same(decode(text), dict(status='checked', profile='scalar-0-readonly-host', functions=3, core_admission='not-run'), 'wrong Source check')
    elif kind == 'api': same(decode(text), expected_api(f), 'wrong full/selected public API')
    elif kind == 'emit':
        same(text, '', 'emit used stdout')
        require(type(artifact['core']) is str and artifact['core'].strip(), 'missing emitted Core')
        mapping = artifact['map']; require(mapping.get('source') == 'source.vive' and type(mapping.get('mappings')) is list and mapping['mappings'], 'missing Source map')
        source = next(t for t in f['packet']['treatments'] if t['id'] == spec['unit']['treatment'])['files']['source.vive'].splitlines()
        for point in mapping['mappings']:
            require(all(type(point.get(key)) is int and point[key] > 0 for key in ('core_line', 'line', 'column')), 'invalid map coordinates')
            require(point['core_line'] <= len(artifact['core'].splitlines()) and point['line'] <= len(source)
                    and point['column'] <= len(source[point['line'] - 1]) + 1 and point.get('source', 'source.vive') == 'source.vive', 'map outside source')
    elif kind == 'snapshot':
        same(decode(text), artifact['snapshot'], 'snapshot summary differs')
        snapshot(artifact['snapshot'], f, spec['fixture'], spec['unit'], artifact)
    elif kind == 'reference':
        same(artifact['inputs'], reference_inputs(spec['unit']), 'changed input tape')
        same(decode(text), reference_expected(spec['unit']), 'wrong Reference literal')
        same(artifact['reference'], decode(text), 'raw/summary Reference differs')
    elif kind == 'export':
        require(text.strip(), 'empty Rust export'); same(artifact['rust'], text, 'raw Rust differs')
        same(artifact['observer'], render_observer(spec['unit']), 'observer contains changed inputs/ABI')
    elif kind == 'build': same(text, '', 'build stdout')
    elif kind == 'native': same(decode(text), native_expected(spec['row']), 'wrong native literal/allocator/input observation')
    else: raise ValueError('unknown actor')


def git_obligations(report):
    revision, build = report['source_revision'], report['core_tools_built_from']
    head = (['rev-parse', 'HEAD'], revision + '\n')
    status = (['status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS], '')
    result = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
        (['diff', build, revision, '--', 'core'], ''), (['check-ignore', report['artifacts_relative']], report['artifacts_relative'] + '\n')]
    result += [(['rev-parse', revision + ':' + path], report['source_objects'][path] + '\n') for path in DEPENDENCIES]
    result += [(['show', pin + ':' + path], frozen(path)) for path, pin in FREEZES.items()]
    for _ in range(COUNTS['commands']): result += [head, status, head, status]
    return [*result, head, status]


def validate_report(report, f):
    try: return _validate(report, f)
    except (KeyError, TypeError, IndexError, AttributeError, RuntimeError) as error:
        raise ValueError('malformed projection runtime receipt: ' + str(error)) from error


def _validate(report, f):
    same(report['format'], 'surface-projection-catalog-runtime-1', 'wrong receipt format')
    same(f, contracts(), 'changed frozen data'); same(report['contracts'], f, 'changed retained contracts')
    same(report['status'], PASSED, 'incomplete runtime'); same(report['coverage'], COUNTS, 'wrong coverage')
    same(report['separate_cohorts'], SEPARATE, 'overstated separate gates')
    require(all(report[key] is True for key in ('source_execution', 'reference_execution', 'native_execution', 'artifacts_verified')), 'unexecuted runtime')
    same(report['environment'], dict(VIVE_LOOP_PROFILE=None, RUSTUP_AUTO_INSTALL='0'), 'wrong environment')
    same(report['initializers_before'], [dict(path=p, present=False) for p in INITIALIZERS], 'unreviewed initializer')
    same(report['initializers_after'], report['initializers_before'], 'initializer appeared')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(report[key]) is str and re.fullmatch('[0-9a-f]{40}', report[key]), 'mutable revision')
        same(rt.git_read('rev-parse', '--verify', report[key] + '^{commit}').strip(), report[key], 'unknown revision')
    same(rt.git_read('diff', report['core_tools_built_from'], report['source_revision'], '--', 'core'), '', 'stale Core build')
    c.artifact_relative(report['artifacts_relative'])
    same(sorted(report['source_objects']), sorted(DEPENDENCIES), 'wrong dependency set')
    for path in DEPENDENCIES: same(rt.git_read('rev-parse', report['source_revision'] + ':' + path).strip(), report['source_objects'][path], 'wrong dependency object')
    same(report['freezes'], [dict(path=p, revision=r) for p, r in FREEZES.items()], 'wrong freezes')
    same(report['source_files'], source_files(f), 'changed Source graphs')
    same(report['fixtures'], fixtures(f, report['artifacts_relative']), 'wrong provider changes')
    same(report['protection'], protection(f, report['artifacts_relative']), 'wrong source/fixture protection')
    same(report['protection_after'], report['protection'], 'final protection changed')
    tools = report['tools']; same(sorted(tools), ['lake', 'python', 'rustc', 'target'], 'wrong tools')
    require(all(type(value) is str and value for value in tools.values()) and re.fullmatch('[A-Za-z0-9_.-]+', tools['target']), 'invalid tool target/path')
    require(all(value.startswith(('/', '$VIVE_ROOT/', '$RUN_ROOT/')) for key, value in tools.items() if key != 'target'), 'tools must have resolved paths')
    builder = f['packet']['freezes']['fixture_builder']
    same(rt.git_read('rev-parse', report['source_revision'] + ':' + builder['path']).strip(),
         rt.git_read('rev-parse', builder['revision'] + ':' + builder['path']).strip(), 'fixture builder changed from frozen contract')
    specs = obligations(report, f)
    commands = unique(report['commands'], lambda row: row['label'], 'runtime actor')
    same(list(commands), [spec['label'] for spec in specs], 'missing/extra/reordered actors')
    artifacts = unique(report['artifacts'], lambda row: row['id'], 'artifact')
    same(list(artifacts), [item['id'] for item in units(f)], 'missing/extra/reordered artifact')
    for spec in specs: validate_actor(spec, commands[spec['label']], artifacts[spec['unit']['id']] if 'unit' in spec else None, report, f)
    for group in groups(f): same(decode(commands[group + '-provider-before']['stdout']), decode(commands[group + '-provider-after']['stdout']), 'provider changed within group')
    for artifact in artifacts.values():
        same(sorted(artifact['files']), sorted(FILES), 'wrong artifact file inventory')
        for name in FILES:
            state = artifact['files'][name]
            same({key: state[key] for key in ('kind', 'canonical', 'mode')}, dict(kind='regular-file', canonical='$RUN_ROOT/' + artifact['id'] + '/' + name, mode='0644'), 'artifact path/kind/mode changed')
            key = {'generated.vive': 'core', 'source-map.json': 'map', 'inputs.json': 'inputs', 'generated.rs': 'rust', 'observer.rs': 'observer'}[name]
            same(decode(state['text']) if name.endswith('.json') else state['text'], artifact[key], 'retained artifact text differs')
    guards = git_obligations(report); same(len(report['git_commands']), len(guards), 'wrong Git coverage')
    for i, (row, (argv, stdout)) in enumerate(zip(report['git_commands'], guards)):
        require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed Git guard')
        same({key: row[key] for key in ('label', 'argv', 'cwd', 'stdout', 'stderr')},
             dict(label='git-' + str(i), argv=['git', *argv], cwd='$VIVE_ROOT', stdout=stdout, stderr=''), 'wrong exact Git guard')
    endings = [(i + 1, spec) for i, spec in enumerate(specs) if spec.get('retire_after')]
    require(type(report['cleanup']) is list and len(report['cleanup']) == 56, 'missing output retirement')
    for row, (count, spec) in zip(report['cleanup'], endings):
        same([row['path'], row['after_label'], row['completed_commands']], [spec['argv'][0], spec['label'], count], 'retirement delayed/wrong output')
        require(row['removed'] is True and row['absent_after'] is True, 'owned output remains')
        same(row['active_consumers'], [], 'retired active output')
        require(all(type(row[key]) is int and row[key] >= 0 for key in ('recovered_bytes', 'recovered_allocated_bytes')), 'bad cleanup bytes')
    same(report['remaining_outputs'], [], 'outputs remain')
    for key in ('recovered_bytes', 'recovered_allocated_bytes'):
        require(type(report[key]) is int and report[key] == sum(row[key] for row in report['cleanup']), 'wrong recovery sum')
    return dict(commands=373, groups=7, units=28, Reference=52, native=104, builds=56)


def read_exact(path):
    text = support.read_regular(path)
    require(path.read_bytes() == text.encode('utf-8'), 'changed UTF-8/newline bytes: ' + str(path))
    return text


def capture_failure(row, error, normalize):
    """Preserve process-helper streams even when a protection read then fails."""
    def stream(name):
        value = getattr(error, name, '') or ''
        return normalize(value.decode('utf-8', errors='replace') if isinstance(value, bytes) else value)
    row.update(outcome=type(error).__name__, stdout=stream('stdout'), stderr=stream('stderr'))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args(argv)
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from), 'use the full actual Core build revision')
    out = args.artifacts.absolute()
    require(out.resolve() == out and out.is_relative_to(ROOT / '.local/object-model-research')
            and out != ROOT / '.local/object-model-research', 'use a fresh canonical owned ignored directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(native_backend="c", format='surface-projection-catalog-runtime-1', status='running', commands=[], git_commands=[],
        artifacts=[], cleanup=[], fixtures=[], source_files=[], source_objects={}, freezes=[],
        artifacts_relative=out.relative_to(ROOT).as_posix(), artifacts_verified=False,
        recovered_bytes=0, recovered_allocated_bytes=0, remaining_outputs=[],
        source_execution=False, reference_execution=False, native_execution=False,
        environment=dict(VIVE_LOOP_PROFILE=os.environ.get('VIVE_LOOP_PROFILE'), RUSTUP_AUTO_INSTALL='0'),
        limits='Thirteen frozen literals, catalogue and exact-prototype treatments, two requested emission styles. '
               'Synthetic metadata, Source refusals, editing/freshness, call traces, tokenizer, performance, '
               'deployment size and whole-agent work are separate. Input construction, host projections and '
               'allocator instrumentation are trusted; no universal purity/no-copy/native theorem follows.')
    env = {**os.environ, 'RUSTUP_AUTO_INSTALL': '0'}
    owned, artifacts, protected_paths = [], {}, {}
    f, interrupted, result = None, None, 1

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')
    def normalized(value):
        return decode(norm(json.dumps(value)))
    journal = journal_api.CheckpointJournal(out, report, normalized)
    def save():
        journal.checkpoint(report)
        journal.progress(report)
    def git(*arguments):
        row = dict(label='git-' + str(len(report['git_commands'])),
                   argv=list(map(norm, ['git', *arguments])), cwd='$VIVE_ROOT', outcome='attempted')
        report['git_commands'].append(row); save()
        try:
            process = run_process(['git', *arguments], cwd=ROOT, timeout=30, env=env)
        except BaseException as error:
            capture_failure(row, error, norm); save(); raise
        row.pop('outcome')
        row.update(returncode=process.returncode, stdout=norm(process.stdout), stderr=norm(process.stderr)); save()
        require(process.returncode == 0 and not process.stderr, 'Git provenance failed: ' + process.stderr)
        return process.stdout
    def initializers():
        return [dict(path=path, present=(ROOT / path).exists() or (ROOT / path).is_symlink()) for path in INITIALIZERS]
    def unchanged():
        same(git('rev-parse', 'HEAD').strip(), report['source_revision'], 'HEAD changed during replay')
        same(git('status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS), '', 'guarded dependency is dirty')
        require(not any(row['present'] for row in initializers()), 'unexpected package initializer')
    def regular_directory(path, names):
        require(stat.S_ISDIR(path.lstat().st_mode) and path.resolve() == path, 'directory changed kind/resolution')
        same(sorted(child.name for child in path.iterdir()), sorted(names), 'directory inventory changed')
    def protected():
        regular_directory(out / 'sources', [row['treatment'] for row in report['source_files']])
        for treatment in report['source_files']:
            regular_directory(out / 'sources' / treatment['treatment'], [row['logical'] for row in treatment['files']])
        for fixture in report['fixtures']:
            regular_directory(out / fixture['id'], ['provider.vive'])
        return normalized({name: dict(kind='regular-file', canonical=str(path.resolve()),
            mode=format(stat.S_IMODE(path.lstat().st_mode), '04o'), text=read_exact(path))
            for name, path in protected_paths.items()})
    def artifact_files(directory):
        regular_directory(directory, FILES)
        return {name: dict(kind='regular-file', canonical=norm(directory / name),
            mode=format(stat.S_IMODE((directory / name).lstat().st_mode), '04o'),
            text=norm(read_exact(directory / name))) for name in FILES}
    def write_new(path, text):
        with path.open('x', encoding='utf-8', newline='') as stream:
            stream.write(text)
        path.chmod(0o644)
    def retire(path, label):
        if any(row['path'] == norm(path) for row in report['cleanup']): return
        require(path in owned and path.parent.resolve().is_relative_to(out), 'retirement escaped owned output')
        row = dict(path=norm(path), after_label=label, completed_commands=len(report['commands']),
            active_consumers=retirement.active_consumers(path), removed=False, absent_after=False,
            recovered_bytes=0, recovered_allocated_bytes=0)
        if not row['active_consumers']:
            if path.exists() or path.is_symlink():
                info = path.lstat()
                require(stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid(), 'unexpected owned binary kind/owner')
                row.update(recovered_bytes=info.st_size, recovered_allocated_bytes=info.st_blocks * 512)
                path.unlink()
            row.update(removed=True, absent_after=not path.exists() and not path.is_symlink())
        report['cleanup'].append(row)
        for key in ('recovered_bytes', 'recovered_allocated_bytes'):
            report[key] = sum(value[key] for value in report['cleanup'])
        save()
        require(row['removed'] and row['absent_after'], 'active output retained; qualification stops')
    def cleanup():
        for path in owned:
            if any(row['path'] == norm(path) for row in report['cleanup']): continue
            try: retire(path, 'failure-cleanup')
            except BaseException as error:
                report.setdefault('cleanup_errors', []).append(type(error).__name__ + ': ' + str(error)); save()
        report['remaining_outputs'] = [norm(path) for path in owned if path.exists() or path.is_symlink()]
        save()
    def actor(spec):
        unchanged()
        arguments = [value.replace('$RUN_ROOT', str(out)).replace('$VIVE_ROOT', str(ROOT)) for value in spec['argv']]
        cwd = spec['cwd'].replace('$VIVE_ROOT', str(ROOT))
        item, artifact, directory = spec.get('unit'), None, None
        if item:
            directory = out / item['id']
            if spec['kind'] == 'emit':
                directory.mkdir()
                artifact = dict(id=item['id']); artifacts[item['id']] = artifact; report['artifacts'].append(artifact)
            else: artifact = artifacts[item['id']]
            if spec['kind'] == 'reference':
                artifact['inputs'] = reference_inputs(item)
                write_new(directory / 'inputs.json', json.dumps(artifact['inputs']) + '\n')
                report['source_execution'] = report['reference_execution'] = True
            if spec['kind'] == 'build':
                same(artifact_files(directory), artifact['files'], 'build inputs changed')
                owned.append(Path(arguments[-1]))
            if spec['kind'] == 'native': report['native_execution'] = True
        row = dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], outcome='attempted', protected_before=protected())
        same(row['protected_before'], report['protection'], 'protected source changed before actor')
        report['commands'].append(row); save()
        try:
            process = run_process(arguments, cwd=cwd, timeout=spec['timeout'], env=env)
        except BaseException as error:
            capture_failure(row, error, norm)
            try: row['protected_after'] = protected()
            except BaseException as capture_error: row['protected_after_error'] = str(capture_error)
            save(); raise
        row.pop('outcome')
        row.update(returncode=process.returncode, stdout=norm(process.stdout), stderr=norm(process.stderr)); save()
        try: row['protected_after'] = protected()
        except BaseException as error:
            row['protected_after_error'] = type(error).__name__ + ': ' + str(error); save(); raise
        save()
        same(row['protected_after'], report['protection'], 'actor changed protected sources')
        require(process.returncode == 0 and not process.stderr, spec['label'] + ': ' + process.stderr[-3000:])
        kind = spec['kind']
        if kind == 'emit': artifact.update(core=norm(read_exact(directory / 'generated.vive')),
            map=normalized(decode(read_exact(directory / 'source-map.json'))))
        elif kind == 'snapshot': artifact['snapshot'] = decode(row['stdout'])
        elif kind == 'reference': artifact['reference'] = decode(row['stdout'])
        elif kind == 'export':
            artifact.update(rust=row['stdout'], observer=render_observer(item))
            write_new(directory / 'generated.rs', process.stdout)
            write_new(directory / 'observer.rs', artifact['observer'])
            artifact['files'] = artifact_files(directory)
        validate_actor(spec, row, artifact, report, f)
        unchanged(); save()
        if kind == 'native' and spec.get('retire_after'): retire(Path(arguments[0]), spec['label'])
        return row['stdout']

    try:
        require(report['environment']['VIVE_LOOP_PROFILE'] is None, 'unset VIVE_LOOP_PROFILE')
        report['initializers_before'] = initializers()
        report['source_revision'] = git('rev-parse', 'HEAD').strip()
        report['core_tools_built_from'] = git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip()
        same(report['core_tools_built_from'], args.core_tools_built_from, 'Core build resolved elsewhere')
        unchanged()
        same(git('diff', args.core_tools_built_from, report['source_revision'], '--', 'core'), '', 'actual Core build is stale')
        same(git('check-ignore', report['artifacts_relative']).strip(), report['artifacts_relative'], 'output is not ignored')
        report['source_objects'] = {path: git('rev-parse', report['source_revision'] + ':' + path).strip() for path in DEPENDENCIES}
        f = contracts(); report['contracts'] = f; report['separate_cohorts'] = dict(SEPARATE)
        for path, pin in FREEZES.items():
            text = git('show', pin + ':' + path)
            same(text, read_exact(ROOT / path), 'frozen input changed: ' + path)
            report['freezes'].append(dict(path=path, revision=pin))
        for fixture in fixtures(f, report['artifacts_relative']):
            directory = out / fixture['id']; directory.mkdir()
            write_new(directory / 'provider.vive', fixture['text']); report['fixtures'].append(fixture)
            protected_paths[fixture['path']] = directory / 'provider.vive'
        for treatment in source_files(f):
            directory = out / 'sources' / treatment['treatment']; directory.mkdir(parents=True)
            for row in treatment['files']:
                path = directory / row['logical']; write_new(path, row['text']); protected_paths[row['canonical']] = path
            report['source_files'].append(treatment)
        protected_paths.update({'$VIVE_ROOT/' + path: ROOT / path for path in (c.PROVIDER, c.HOST)})
        report['protection'] = protected()
        same(report['protection'], protection(f, report['artifacts_relative']), 'initial protection differs')
        paths = [shutil.which(str(value)) for value in (sys.executable, args.lake, args.rustc)]
        require(all(paths), 'required Python/Lake/Rust compiler unavailable')
        python, lake, rustc = [Path(path).absolute() for path in paths]
        report['tools'] = dict(python=norm(python), lake=norm(lake), rustc=norm(rustc), target='pending')
        specs = obligations(report, f)
        actor(specs[0]); verbose = actor(specs[1])
        targets = [line[6:] for line in verbose.splitlines() if line.startswith('host: ')]
        require(len(targets) == 1 and re.fullmatch('[A-Za-z0-9_.-]+', targets[0]), 'missing unique actual Rust target')
        report['tools']['target'] = targets[0]
        for spec in obligations(report, f)[2:]: actor(spec)
        for artifact in report['artifacts']:
            same(artifact_files(out / artifact['id']), artifact['files'], 'retained files changed at final boundary')
        report['protection_after'] = protected()
        same(report['protection_after'], report['protection'], 'protected source changed at final boundary')
        report['artifacts_verified'] = True
        cleanup(); require(not report.get('cleanup_errors') and not report['remaining_outputs'], 'cleanup incomplete')
        unchanged(); report['initializers_after'] = initializers()
        report.update(coverage=dict(COUNTS), status=PASSED)
        report['validated'] = validate_report(normalized(report), f); save(); result = 0
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error))
        try: save()
        except BaseException as journal_error: report['journal_error'] = str(journal_error)
        if isinstance(error, (KeyboardInterrupt, SystemExit)): interrupted = error
    finally:
        try: cleanup()
        except BaseException as error:
            result = 1; report.update(status='failed', error='cleanup: ' + type(error).__name__ + ': ' + str(error))
        try:
            validator = (lambda data: validate_report(data, f)) if result == 0 else journal_api.validate_failed_report
            journal.finalize(report, validator)
        except BaseException as error:
            result = 1; report.update(status='failed', journal_error=type(error).__name__ + ': ' + str(error))
            try: journal_api.write_report_exclusive(out / 'report.json', normalized(report), journal_api.validate_failed_report)
            except BaseException: pass
        try: journal.progress(report, force=True)
        except BaseException: pass
        journal.close()
    if interrupted is not None: raise interrupted
    if result:
        print(report.get('error', report.get('journal_error', 'projection replay failed')), file=sys.stderr)
        return 1
    print('PASS: catalog13 and explicit control; 52 Reference/104 native; 56 Rust outputs retired. Separate cohorts unclaimed.')
    return 0


if __name__ == '__main__': raise SystemExit(main())
