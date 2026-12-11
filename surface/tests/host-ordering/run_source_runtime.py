#!/usr/bin/env python3
"""Replay frozen Source host contracts through checked Core and safe Rust.

The existing HostReference transport and Rust input/allocator observer are reused
trusted observers, not independent decision oracles. Answers come only from the
earlier literal Source plan. These finite calls prove no universal getter purity,
lifetime, Sorted, zero-copy, token-cost or performance property.
"""
import argparse
from copy import deepcopy
from functools import lru_cache
import hashlib
from importlib import import_module
import json
from pathlib import Path
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

transport = import_module('surface.tests.host-ordering.check_core')
native = import_module('surface.tests.host-ordering.run_native')
SOURCE_FREEZE = '062c7bfb846537c8f4d7c13666584d65e45c7fb6'
FREEZES = {
    'surface/tests/host-ordering/source-plan.json': SOURCE_FREEZE,
    'surface/tests/host-ordering/behavior.json': '4dcb3af2d02ac2090bcb9884f1c1d957494a746a',
    'surface/tests/host-ordering/provider-cases.json': '794c15428f7e7c2d3866b800d85d0a9ac02ebc68',
    'surface/tests/host-ordering/provider.vive': SOURCE_FREEZE,
    'core/bench/defradb-ordering/host.vive': SOURCE_FREEZE,
}
DEPENDENCIES = ('core', 'surface/compiler', 'surface/tools', 'surface/vive',
                'surface/tests/cross_layer/processes.py', 'surface/tests/host-ordering')
TREES = ('core', 'surface/compiler', 'surface/tools', 'surface/tests/host-ordering',
         'surface/tests/cross_layer', 'surface/vive')
STYLES = ('inline', 'shared')
MODES = {'O0': ['-C', 'opt-level=0'], 'O3': ['-C', 'opt-level=3']}
SYMBOL = 'surface_export'
PASSED = 'passed-Source-host-Reference-nativeRust-runtime'
NATIVE_PASSED = 'passed-Source-host-Reference-native-bindings-runtime'
# Source signatures, independently transcribed from the frozen plan. No emitted
# declaration or API chooses these roots, output widths or named tag order.
CASE_SHAPES = {
    'ordering-direct': ('ordering_reply', 'host_ordering', 2, 'Code', 2),
    'nested-whole-host-helpers': ('ordering_reply', 'host_helpers', 2, 'Code', 2),
    'imported-helper-alias-named-host': ('ordering_reply', 'host_client', 2, 'lib.ordering.Code', 2),
    'unused-two-host-roots': ('unused_roots', 'host_unused', 2, None, None),
    'first_desc7-guarded': ('first7_reply', 'host_control', 1, 'N', 255),
    'first_desc0-guarded': ('first0_reply', 'host_control', 1, 'N', 255),
    'success_wide-guarded': ('success_wide_narrow', 'host_control', 1, 'N', 255),
    'error_wide-guarded': ('error_wide_narrow', 'host_control', 1, 'N', 255),
    'success_max-guarded': ('success_max_narrow', 'host_control', 1, 'N', 255),
    'error_max-guarded': ('error_max_narrow', 'host_control', 1, 'N', 255),
    'ignore-valid-error7': ('ignore_first7', 'host_control', 1, None, None),
    'ignore-wide-success': ('ignore_success_wide', 'host_control', 1, None, None),
    'ignore-wide-error': ('ignore_error_wide', 'host_control', 1, None, None),
    'success_wide-allowed-by-domain': ('success_wide_allowed', 'host_control', 1, 'N', 4294967295),
    'error_wide-allowed-by-domain': ('error_wide_allowed', 'host_control', 1, 'N', 4294967295),
}
COUNTS = dict(source_cases=15, histories=74, source_checks=15, source_apis=15,
              provider_admissions=2, provider_snapshots=4, core_units=30,
              core_admissions=30, declaration_snapshots=30, reference_observations=148,
              exports=30, builds=60, native_observations=296, commands=545)


from surface.tests.cross_layer.native_commands import interface_command

def require(condition, message):
    if not condition:
        raise ValueError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def decode(text):
    def fields(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'duplicate JSON field: ' + key)
            result[key] = value
        return result
    return json.loads(text, object_pairs_hook=fields)


def unique(rows, key, label):
    result = {}
    require(type(rows) is list, label + ' collection must be an array')
    for row in rows:
        identity = key(row)
        require(identity not in result, 'duplicate ' + label + ': ' + str(identity))
        result[identity] = row
    return result


def git_read(*argv):
    result = run_process(['git', *argv], cwd=ROOT, timeout=30)
    require(result.returncode == 0 and not result.stderr, 'cannot read immutable Git evidence')
    return result.stdout


def check_source_objects(report, paths):
    names = [report['source_revision'] + ':' + path for path in paths]
    objects = git_read('rev-parse', *names).splitlines()
    same(report['source_objects'], dict(zip(paths, objects, strict=True)), 'source object differs')


@lru_cache(maxsize=8)
def frozen_text(path):
    require(path in FREEZES, 'unreviewed frozen source')
    return git_read('show', FREEZES[path] + ':' + path)


def build_units(plan, behavior, controls):
    """Select frozen inputs and authored ABI facts without executing an oracle."""
    same(plan['format'], 'host-ordering-source-plan-1', 'wrong Source cohort')
    cases = unique(plan['cases'], lambda row: row['id'], 'Source case')
    require(len(cases) == 41 and len(plan['authority_controls']) == 13, 'changed Source cohort')
    same([name for name, row in cases.items() if row.get('semantic_set')], list(CASE_SHAPES),
         'changed runtime Source cases or order')
    corpora = {'behavior': unique(behavior['cases'], lambda row: row['id'], 'behavior input'),
               'providers': unique(controls['cases'], lambda row: row['id'], 'provider input')}
    require(len(corpora['behavior']) == 36 and len(corpora['providers']) == 12, 'changed literal corpus')
    result = []
    for identity, (semantic, module, root_count, domain, high) in CASE_SHAPES.items():
        case = cases[identity]
        same(case['candidate']['status'], 'checked', 'runtime case must be admitted')
        same(case['semantic_set'], semantic, 'changed Source semantic set')
        same(case['provider'], 'ordering' if root_count == 2 else 'controls', 'changed Source provider')
        same(case['entry'], 'run', 'changed Source entry')
        rows = plan['semantic_sets'][semantic]
        unique(rows, lambda row: row['id'], 'Source semantic input')
        if 'observation_ids' in case:
            requested = case['observation_ids']
            require(type(requested) is list and len(set(requested)) == len(requested), 'ambiguous Source subset')
            rows = [row for row in rows if row['id'] in requested]
            same([row['id'] for row in rows], requested, 'Source subset is not the frozen ordered subset')
        inputs = []
        for row in rows:
            require(row['corpus'] in corpora and row['id'] in corpora[row['corpus']], 'unknown literal input')
            source = row['source']
            require(set(source) == {'outcome', 'payload'} and type(source['payload']) is list,
                    'malformed literal Source outcome')
            require(source['outcome'] in ('ok', 'err', 'result-domain-trap'), 'unsupported literal Source outcome')
            if source['outcome'] == 'result-domain-trap':
                same(source['payload'], [], 'Source trap must publish no payload')
            elif domain is None:
                require(source['outcome'] == 'ok' and len(source['payload']) == 1 and
                        type(source['payload'][0]) is bool, 'Bool Source literal must remain Boolean')
            else:
                require(len(source['payload']) == 1 and type(source['payload'][0]) is int and
                        0 <= source['payload'][0] <= high, 'named Source literal outside its declared domain')
            value = corpora[row['corpus']][row['id']]
            inputs.append(dict(id=row['id'], order=deepcopy(value['order']),
                               **({'index': deepcopy(value['index'])} if root_count == 2 else {}),
                               source=deepcopy(source)))
        require(bool(inputs), 'Source runtime case has no history')
        roots = ['Order', 'Index'] if root_count == 2 else ['Order']
        root_names = ['order', 'index'] if root_count == 2 else ['input']
        for style in STYLES:
            result.append(dict(id=identity + '/' + style, case=identity, style=style, entry='run',
                provider=case['provider'], files=deepcopy(case['files']), module=module,
                input_records=roots, input_names=root_names, result='Bool' if domain is None else 'Reply',
                domain=domain, domain_high=high, outputs=1 if domain is None else 2, rows=deepcopy(inputs)))
    same([len(result), sum(len(unit['rows']) for unit in result)], [30, 148], 'changed runtime coverage')
    return result


def project_source(row, unit):
    """Project frozen Source outcomes; never erase an ordinary Err payload."""
    outcome, payload = row['source']['outcome'], row['source']['payload']
    if outcome == 'result-domain-trap':
        return dict(ok=False, words=[])
    if unit['result'] == 'Bool':
        require(outcome == 'ok' and len(payload) == 1 and type(payload[0]) is bool, 'invalid Bool literal')
        return dict(ok=True, words=[int(payload[0])])
    require(outcome in ('ok', 'err') and len(payload) == 1 and type(payload[0]) is int,
            'invalid named Source literal')
    return dict(ok=True, words=[0 if outcome == 'err' else 1, payload[0]])


def reference_inputs(unit):
    return [dict(id=row['id'], procedure=SYMBOL, inputs=[transport.host_order(row['order']), *(
        [transport.host_index(row['index'])] if len(unit['input_records']) == 2 else [])]) for row in unit['rows']]


def expected_reference(unit):
    inputs = reference_inputs(unit)
    return [dict(id=row['id'], **project_source(row, unit), fault=None, allocations=0,
                 owners_created=0, owners_released=[], elements_held=0,
                 byte_regions=transport.text_regions(offered['inputs'])) for row, offered in zip(unit['rows'], inputs)]


def expected_native(row, unit):
    return dict(**project_source(row, unit), allocations=dict(alloc=0, alloc_zeroed=0, realloc=0, dealloc=0),
                unchanged_input=True)


def render_observer(unit):
    """Reuse the reviewed input/allocation observer, with an authored carrier."""
    shape = dict(input_records=unit['input_records'], capture=True, result_carrier='Option<(u64,u64)>')
    text = native.render_observer(shape, unit['rows'])
    if unit['result'] == 'Bool':
        # These exact edits adapt a trusted template, not generated Rust. The
        # concrete lifetime fn check remains, with no ABI reinterpretation.
        require(text.count('Option<(u64,u64)>') == 2, 'changed trusted observer carrier anchors')
        old = 'Some((tag,value)) => publish(true,Some(tag),Some(value),counts,unchanged),'
        require(text.count(old) == 1, 'changed trusted observer publication anchor')
        text = text.replace('Option<(u64,u64)>', 'Option<u64>').replace(
            old, 'Some(value) => publish(true,Some(value),None,counts,unchanged),')
    return text


def expected_api(unit, plan):
    named = unit['result'] != 'Bool'
    result = ('lib.ordering.Reply' if unit['case'] == 'imported-helper-alias-named-host' else 'Reply') if named else 'Bool'
    roots = unit['input_records']
    schema = plan['host_schema'] if len(roots) == 2 else plan['host_schema'][:2]
    contract = dict(profile='scalar-0-readonly-host', module=unit['module'],
        domains={unit['domain']: [0, unit['domain_high']]} if named else {},
        functions={'run': dict(parameters=[[name, {'host': kind}] for name, kind in zip(unit['input_names'], roots)],
                               result=result, access={name: 'view' for name in unit['input_names']})},
        hosts=deepcopy(schema))
    if named:
        contract['sums'] = {result: [['Err', [unit['domain']]], ['Ok', [unit['domain']]]]}
    fingerprint = hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    return dict(**contract, fingerprint=fingerprint)


def check_declaration(interface, unit, plan):
    procedures = unique(interface['procedures'], lambda row: row['name'], 'checked Core procedure')
    require(SYMBOL in procedures, 'missing checked Source export')
    procedure = procedures[SYMBOL]
    same([procedure[key] for key in ('params', 'keyParams', 'orderParams')], [[], [], []], 'generic Source export')
    formals = procedure['formals']
    require(type(formals) is list and len({f['name'] for f in formals}) == len(formals), 'ambiguous Core formals')
    wanted = [dict(ty={'kind': 'host-record', 'name': name}, entry=True, ok=True, err=True)
              for name in unit['input_records']]
    wanted += [dict(ty={'kind': 'word'}, entry=False, ok=True, err=False)] * unit['outputs']
    same([{key: formal[key] for key in ('ty', 'entry', 'ok', 'err')} for formal in formals], wanted,
         'Source/Core ABI differs from independent signature')
    for index, formal in enumerate(formals):
        require(type(formal['name']) is str and bool(formal['name']), 'malformed Core formal name')
        require(all(formal.get(key) is None for key in ('loanFrom', 'loanFromAny', 'pairedFrom')),
                'unexpected Core returned loan')
        if index < len(unit['input_records']):
            require(formal.get('valueInput') is True, 'host input lost exact retained val contract')
    check_schema(interface, plan)


def check_schema(interface, plan):
    nominals = unique(interface['nominals'], lambda row: row['name'], 'checked host declaration')
    for expected in plan['host_schema']:
        require(expected['name'] in nominals, 'missing checked host declaration')
        actual = nominals[expected['name']]
        require(actual.get('hostView') is True, 'missing exact checked host marker')
        same(actual['fields'], [{'name': field['name'], 'ty': field['type']} for field in expected['fields']],
             'checked host schema changed')
        same({key: actual[key] for key in ('params', 'resource', 'hostOwned', 'anchor', 'constructible')},
             dict(params=[], resource=False, hostOwned=False, anchor=None, constructible=True), 'host availability changed')
        require(all(actual.get(key) is None for key in ('anchorView', 'anchorField', 'pairedRoots', 'pairedFields')),
                'unexpected host custody metadata')


def provider_sources(identity, plan):
    paths = [plan['providers'][identity]['source']]
    if identity == 'controls':
        paths.append('core/bench/defradb-ordering/host.vive')
    return [['$VIVE_ROOT/' + path, frozen_text(path)] for path in paths]


def check_snapshot(snapshot, source, sources, unit, plan):
    require(type(snapshot['version']) is int and snapshot['version'] == 1, 'wrong checked snapshot version')
    same(snapshot['entry'], source, 'wrong checked snapshot entry')
    same(snapshot['sources'], sources, 'checked source text/order/closure changed')
    if unit is None:
        check_schema(snapshot['interface'], plan)
    else:
        check_declaration(snapshot['interface'], unit, plan)


def _command(row, argv, cwd):
    require(type(row) is dict and type(row.get('returncode')) is int and row['returncode'] == 0 and
            'outcome' not in row, 'failed or interrupted command cannot qualify')
    require(type(row.get('stdout')) is str and type(row.get('stderr')) is str and not row['stderr'],
            'lost or unexpected command streams')
    require(type(row.get('argv')) is list and bool(row['argv']) and
            all(type(arg) is str for arg in row['argv']) and bool(row['argv'][0]), 'malformed command arguments')
    same(row['argv'], argv, 'wrong retained command arguments')
    same(row['cwd'], cwd, 'wrong retained command working directory')
    return row['stdout']


def git_obligations(data, units):
    revision, build = data['source_revision'], data['core_tools_built_from']
    relative = data['artifacts_relative']
    require(type(relative) is str and Path(relative).as_posix() == relative and
            not Path(relative).is_absolute() and len(Path(relative).parts) > 1 and
            Path(relative).parts[0] == '.local' and '..' not in Path(relative).parts, 'invalid artifact location')
    head = (['rev-parse', 'HEAD'], revision + '\n')
    status = (['status', '--porcelain', '--', *DEPENDENCIES], '')
    result = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
              (['diff', build, revision, '--', 'core'], ''), (['check-ignore', relative], relative + '\n')]
    for tree in TREES:
        result.append((['rev-parse', revision + ':' + tree], data['source_trees'][tree] + '\n'))
    for path, freeze in FREEZES.items():
        result.append((['show', freeze + ':' + path], frozen_text(path)))
    for _ in units:
        result += [head, status, head, status]
    result += [head, status]
    return result


def validate_report(data, plan, behavior, controls):
    """Reject incomplete receipts, corrupted literals, pins, artifacts or calls.

    Immutable Git reads bind source/tool trees and contract blobs. A receipt is
    not cryptographic authentication of a forged successful tool transcript.
    """
    try:
        return _validate_report(data, plan, behavior, controls)
    except (KeyError, TypeError, IndexError, RuntimeError) as error:
        raise ValueError('malformed Source runtime receipt: ' + str(error)) from error


def _validate_report(data, plan, behavior, controls):
    same(data['status'], NATIVE_PASSED if data.get('native_backend') == 'c' else PASSED, 'not a complete passing Source runtime receipt')
    require(data['source_execution'] is True and data['reference_execution'] is True and data['native_execution'] is True,
            'runtime execution scope differs')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(data[key]) is str and re.fullmatch('[0-9a-f]{40}', data[key]) is not None, 'non-immutable source/tool revision')
        same(git_read('rev-parse', '--verify', data[key] + '^{commit}').strip(), data[key], 'unknown source/tool revision')
    same(git_read('diff', data['core_tools_built_from'], data['source_revision'], '--', 'core'), '', 'Core tool tree differs')
    same(sorted(data['source_trees']), sorted(TREES), 'wrong executed tree identities')
    for tree in TREES:
        same(git_read('rev-parse', data['source_revision'] + ':' + tree).strip(), data['source_trees'][tree],
             'wrong executed source tree identity')
    for key, value, path in (('plan', plan, 'source-plan.json'), ('behavior', behavior, 'behavior.json'),
                             ('providers', controls, 'provider-cases.json')):
        same(value, decode(frozen_text('surface/tests/host-ordering/' + path)), 'changed supplied frozen contract')
        same(data['contracts'][key], value, 'changed retained frozen contract')
    same(data['freezes'], [{'path': path, 'revision': revision} for path, revision in FREEZES.items()], 'changed source freezes')
    units = build_units(plan, behavior, controls)
    same(data['coverage'], COUNTS, 'runtime counters differ')
    commands = unique(data['commands'], lambda row: row['label'], 'runtime command')
    cases = unique(data['cases'], lambda row: row['id'], 'runtime Source case')
    subjects = unique(data['subjects'], lambda row: row['id'], 'runtime subject')
    observations = unique(data['observations'], lambda row: (row['unit'], row['mode'], row['id']), 'native observation')
    providers = unique(data['providers'], lambda row: row['id'], 'runtime provider')
    same(list(cases), list(CASE_SHAPES), 'Source runtime case coverage differs')
    same(list(subjects), [unit['id'] for unit in units], 'Core unit coverage differs')
    same(list(providers), ['ordering', 'controls'], 'provider coverage differs')
    tools = data['tools']
    for name in ('python', 'lake', 'rustc', 'target'):
        require(type(tools[name]) is str and bool(tools[name]), 'missing runtime tool identity')
    require(re.fullmatch('[A-Za-z0-9_.-]+', tools['target']) is not None, 'invalid actual Rust target')
    wanted_commands = []

    def command(label, argv, cwd='$VIVE_ROOT'):
        argv = interface_command(argv, native=data.get('native_backend') == 'c')
        wanted_commands.append(label)
        require(label in commands, 'missing command: ' + label)
        return _command(commands[label], argv, cwd)

    lean = command('lean-version', [tools['lake'], 'env', 'lean', '--version'], '$VIVE_ROOT/core')
    require(lean.startswith('Lean (version '), 'missing Lean version identity')
    verbose = command('rustc-version', [tools['rustc'], '-vV'])
    same(verbose, tools['rustc_verbose'], 'wrong retained Rust version')
    require('host: ' + tools['target'] in verbose.splitlines(), 'wrong actual Rust target')
    cfg = command('rustc-target-cfg', [tools['rustc'], '--print', 'cfg', '--target', tools['target']]).splitlines()
    same(cfg, tools['rustc_cfg'], 'wrong actual Rust target configuration')
    require('target_pointer_width="64"' in cfg, 'native observer requires actual 64-bit target')
    for identity in ('ordering', 'controls'):
        source = '$VIVE_ROOT/' + plan['providers'][identity]['source']
        require(command(identity + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source]).startswith('checked '),
                'missing actual provider admission')
        raw = decode(command(identity + '-snapshot-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source]))
        same(providers[identity]['before'], raw, 'raw provider snapshot differs')
        check_snapshot(raw, source, provider_sources(identity, plan), None, plan)
    wanted_observations = []
    seen_cases = set()
    for unit in units:
        base = '$RUN_ROOT/' + unit['case']
        directory = base + '/' + unit['style']
        provider = '$VIVE_ROOT/' + plan['providers'][unit['provider']]['source']
        options = ['--core-library', provider, '--core-query', 'compiled', '--lake', tools['lake']]
        if unit['case'] not in seen_cases:
            seen_cases.add(unit['case'])
            retained = cases[unit['case']]
            same(retained['files'], unit['files'], 'changed frozen Source file contents')
            check = decode(command(unit['case'] + '-check', [tools['python'], '$VIVE_ROOT/surface/vive', 'check',
                                    base + '/source.vive', *options]))
            same(retained['check'], check, 'raw Source check/summary differs')
            require(check['status'] == 'checked' and check['profile'] == 'scalar-0-readonly-host' and
                    check['core_admission'] == 'not-run' and type(check['functions']) is int and check['functions'] > 0,
                    'missing actual Source admission')
            api = decode(command(unit['case'] + '-api', [tools['python'], '$VIVE_ROOT/surface/vive', 'api',
                                 base + '/source.vive', '--entry', 'run', *options]))
            same(retained['api'], api, 'raw Source API/summary differs')
            same(api, expected_api(unit, plan), 'wrong Source host schema/signature/fingerprint')
        emit = command(unit['id'] + '-emit', [tools['python'], '$VIVE_ROOT/surface/vive', 'emit-core-export',
            base + '/source.vive', '--entry', 'run', '--calls', unit['style'], '--export-name', SYMBOL,
            '--output', directory + '/generated.vive', '--map', directory + '/source-map.json', *options])
        same(emit, '', 'file emission unexpectedly used stdout')
        artifact = subjects[unit['id']]
        same(artifact['shape'], {key: unit[key] for key in ('input_records', 'outputs', 'result')}, 'changed authored ABI shape')
        require(type(artifact['generated_core']) is str and bool(artifact['generated_core'].strip()), 'missing emitted Core')
        mapping = artifact['source_map']
        require(type(mapping) is dict and mapping.get('source') == 'source.vive' and
                type(mapping.get('mappings')) is list and bool(mapping['mappings']), 'missing Source map')
        for row in mapping['mappings']:
            require(all(type(row.get(key)) is int and row[key] > 0 for key in ('core_line', 'line', 'column')),
                    'malformed Source location map')
        source = directory + '/generated.vive'
        require(command(unit['id'] + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source]).startswith('checked '),
                'missing actual generated Core admission')
        snapshot = decode(command(unit['id'] + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source]))
        same(snapshot, artifact['snapshot'], 'raw checked Core snapshot differs')
        check_snapshot(snapshot, source, [[source, artifact['generated_core']], *provider_sources(unit['provider'], plan)], unit, plan)
        tape = reference_inputs(unit)
        same(artifact['reference_inputs'], tape, 'changed HostReference input tape')
        expected = expected_reference(unit)
        same(artifact['reference_expected'], expected, 'changed literal Reference outcomes')
        actual = decode(command(unit['id'] + '-reference', [tools['lake'], 'env', 'lean', '--run',
            '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', source, directory + '/reference-inputs.json'], '$VIVE_ROOT/core'))
        same(actual, expected, 'actual Source/Core Reference observations differ')
        same(artifact['reference_actual'], actual, 'raw Reference output/summary differs')
        generated = command(unit['id'] + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', source, SYMBOL], '$VIVE_ROOT/core')
        require(bool(generated.strip()), 'empty native Rust export')
        same(artifact['generated_rust'], generated, 'raw/generated Rust differs')
        same(artifact['observer'], render_observer(unit), 'trusted Rust input observer changed')
        for mode, flags in MODES.items():
            binary = directory + '/' + mode + '.bin'
            same(command(unit['id'] + '-' + mode + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'],
                         *flags, '-Dwarnings', directory + '/observer.rs', '-o', binary]), '', 'Rust build used unexpected stdout')
            for index, row in enumerate(unit['rows']):
                key = (unit['id'], mode, row['id'])
                wanted_observations.append(key)
                require(key in observations, 'missing native Source observation')
                record = observations[key]
                same(record['inputs'], {k: row[k] for k in ('order', 'index') if k in row}, 'changed offered native input')
                expected = expected_native(row, unit)
                same(record['expected'], expected, 'changed native literal answer')
                same(record['actual'], expected, 'wrong actual native answer/allocator/input observation')
                actual = decode(command(unit['id'] + '-' + mode + '-' + row['id'], [binary, str(index)]))
                same(actual, expected, 'raw native output differs from literal/summary')
    for identity in ('ordering', 'controls'):
        source = '$VIVE_ROOT/' + plan['providers'][identity]['source']
        snapshot = decode(command(identity + '-snapshot-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source]))
        same(snapshot, providers[identity]['after'], 'raw final provider snapshot differs')
        same(snapshot, providers[identity]['before'], 'provider changed during Source runtime qualification')
    same(list(commands), wanted_commands, 'runtime command coverage/order differs')
    same(list(observations), wanted_observations, 'native observation coverage/order differs')
    require(len(commands) == 545 and len(observations) == 296, 'runtime observation/command count differs')
    obligations = git_obligations(data, units)
    require(len(data['git_commands']) == len(obligations), 'missing/extra Git source guards')
    for index, (row, (argv, stdout)) in enumerate(zip(data['git_commands'], obligations)):
        same(row['label'], 'git-' + str(index), 'Git guard order differs')
        same(_command(row, ['git', *argv], '$VIVE_ROOT'), stdout, 'wrong Git source/tool/freeze guard')
    cleanup = data['cleanup']
    same([row['path'] for row in cleanup], ['$RUN_ROOT/' + unit['id'] + '/' + mode + '.bin'
         for unit in units for mode in MODES], 'owned binary cleanup coverage differs')
    for row in cleanup:
        require(row['removed'] is True and type(row['recovered_allocated_bytes']) is int and
                row['recovered_allocated_bytes'] >= 0 and row['active_consumers'] == [], 'owned Rust output was not safely retired')
    same(data['recovered_allocated_bytes'], sum(row['recovered_allocated_bytes'] for row in cleanup), 'cleanup byte accounting differs')
    return dict(source_cases=15, core_units=30, reference_observations=148, exports=30, builds=60,
                native_observations=296, source=True, native=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from) is not None, 'supply the full actual Core build revision')
    out = args.artifacts.resolve()
    require(out.is_relative_to(ROOT / '.local') and out != ROOT / '.local', 'use an isolated ignored .local directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(native_backend="c", status='running', commands=[], git_commands=[], providers=[], cases=[], subjects=[], observations=[],
                  coverage={key: 0 for key in COUNTS}, cleanup=[], recovered_allocated_bytes=0,
                  source_execution=False, reference_execution=False, native_execution=False,
                  artifacts_relative=out.relative_to(ROOT).as_posix(),
                  limits='Finite synchronous borrowed-host Source wrappers only. Four admitted cases without semantic sets '
                         'remain admission-only. Existing input/allocator observers are trusted and reused. No Source-authored '
                         'ordering algorithm, structural-host refusal, mutation campaign, editor freshness, getter-purity/lifetime/Sorted '
                         'proof, universal zero-copy claim, token-efficiency or performance result.')
    owned = []

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def normalized(value):
        return decode(norm(json.dumps(value)))

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(norm(json.dumps(report, indent=2)) + '\n')
        temporary.replace(out / 'report.json')

    def command(label, argv, cwd=ROOT, git=False):
        argv = interface_command(argv, native=True, root=ROOT)
        collection = report['git_commands' if git else 'commands']
        row = dict(label=label, argv=list(map(norm, argv)), cwd=norm(cwd))
        try:
            result = run_process(argv, cwd=cwd, timeout=30 if git else 180)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''),
                       stderr=norm(getattr(error, 'stderr', '') or ''))
            collection.append(row); save()
            raise
        row.update(returncode=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr))
        collection.append(row); save()
        require(result.returncode == 0 and not result.stderr, label + ': ' + str(result.returncode) + ' ' + result.stderr[-2000:])
        return result.stdout

    def git(*argv):
        return command('git-' + str(len(report['git_commands'])), ['git', *argv], git=True)

    def unchanged():
        same(git('rev-parse', 'HEAD').strip(), report['source_revision'], 'HEAD changed during Source runtime qualification')
        same(git('status', '--porcelain', '--', *DEPENDENCIES), '', 'guarded Source/Core/observer dependency is dirty')

    def snapshot(identity, source, phase, plan, unit=None, generated=None):
        value = decode(command(identity + '-snapshot' + phase, [CORE / '.lake/build/bin/declarations', '--snapshot', source]))
        expected = provider_sources(identity if unit is None else unit['provider'], plan)
        if unit is not None:
            expected = [[norm(source), norm(generated)], *expected]
        check_snapshot(normalized(value), norm(source), expected, unit, plan)
        return normalized(value)

    def cleanup():
        recorded = {row['path'] for row in report['cleanup']}
        for binary in owned:
            if norm(binary) in recorded:
                continue
            consumers = []
            for process in Path('/proc').iterdir():
                if process.name.isdigit():
                    try:
                        if (process / 'exe').resolve() == binary:
                            consumers.append(int(process.name))
                    except (OSError, RuntimeError):
                        continue
            entry = dict(path=norm(binary), active_consumers=consumers, removed=False, recovered_allocated_bytes=0)
            if not consumers and binary.exists() and not binary.is_symlink() and binary.is_file():
                require(binary.parent.resolve().is_relative_to(out), 'cleanup path escaped the owned run')
                entry['recovered_allocated_bytes'] = binary.stat().st_blocks * 512
                binary.unlink(); entry['removed'] = True
            elif not consumers and not binary.exists():
                entry['removed'] = True
            report['cleanup'].append(entry)
        report['recovered_allocated_bytes'] = sum(row['recovered_allocated_bytes'] for row in report['cleanup'])
        save()

    save()
    try:
        report['source_revision'] = git('rev-parse', 'HEAD').strip()
        report['core_tools_built_from'] = git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip()
        same(report['core_tools_built_from'], args.core_tools_built_from, 'actual Core build pin did not resolve exactly')
        unchanged()
        same(git('diff', report['core_tools_built_from'], report['source_revision'], '--', 'core'), '', 'Core differs from actual tool build')
        same(git('check-ignore', report['artifacts_relative']).strip(), report['artifacts_relative'], 'artifacts are not ignored')
        report['source_trees'] = {tree: git('rev-parse', report['source_revision'] + ':' + tree).strip() for tree in TREES}
        for path, freeze in FREEZES.items():
            same(git('show', freeze + ':' + path), (ROOT / path).read_text(), 'changed frozen input: ' + path)
        report['freezes'] = [dict(path=path, revision=freeze) for path, freeze in FREEZES.items()]
        plan, behavior, controls = [decode((HERE / path).read_text()) for path in ('source-plan.json', 'behavior.json', 'provider-cases.json')]
        report['contracts'] = dict(plan=plan, behavior=behavior, providers=controls)
        units = build_units(plan, behavior, controls)
        report['coverage'].update(source_cases=15, histories=74)
        executables = [shutil.which(str(path)) for path in (sys.executable, args.lake, args.rustc)]
        require(all(executables), 'required Python/Lake/Rust tool is unavailable')
        python, lake, rustc = [Path(path).absolute() for path in executables]
        report['tools'] = dict(python=norm(python), lake=norm(lake), rustc=norm(rustc))
        command('lean-version', [lake, 'env', 'lean', '--version'], CORE)
        verbose = command('rustc-version', [rustc, '-vV'])
        fields = {}
        for line in verbose.splitlines():
            if ': ' in line:
                key, value = line.split(': ', 1)
                require(key not in fields, 'duplicate Rust tool identity field'); fields[key] = value
        target = fields.get('host')
        require(type(target) is str and re.fullmatch('[A-Za-z0-9_.-]+', target) is not None, 'missing actual Rust target')
        cfg = command('rustc-target-cfg', [rustc, '--print', 'cfg', '--target', target]).splitlines()
        require('target_pointer_width="64"' in cfg, 'observer requires actual 64-bit Rust target')
        report['tools'].update(target=target, rustc_verbose=verbose, rustc_cfg=cfg)
        for identity in ('ordering', 'controls'):
            source = ROOT / plan['providers'][identity]['source']
            require(command(identity + '-admit', [CORE / '.lake/build/bin/vive', 'check', source]).startswith('checked '), 'provider Core refusal')
            report['coverage']['provider_admissions'] += 1
            before = snapshot(identity, source, '-before', plan)
            report['providers'].append(dict(id=identity, before=before))
            report['coverage']['provider_snapshots'] += 1
        seen_cases = set()
        for unit in units:
            unchanged()
            base = out / unit['case']
            if unit['case'] not in seen_cases:
                seen_cases.add(unit['case']); base.mkdir()
                for name, text in unit['files'].items():
                    path = base / name
                    require(path.resolve().is_relative_to(base), 'Source filename escaped isolated directory')
                    path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text)
                options = ['--core-library', ROOT / plan['providers'][unit['provider']]['source'],
                           '--core-query', 'compiled', '--lake', lake]
                checked = decode(command(unit['case'] + '-check', [python, ROOT / 'surface/vive', 'check', base / 'source.vive', *options]))
                report['coverage']['source_checks'] += 1
                api = decode(command(unit['case'] + '-api', [python, ROOT / 'surface/vive', 'api', base / 'source.vive', '--entry', 'run', *options]))
                same(api, expected_api(unit, plan), 'Source API differs from frozen signature/schema/fingerprint')
                report['cases'].append(dict(id=unit['case'], files=unit['files'], check=checked, api=api))
                report['coverage']['source_apis'] += 1
            directory = base / unit['style']; directory.mkdir()
            source = directory / 'generated.vive'
            options = ['--core-library', ROOT / plan['providers'][unit['provider']]['source'], '--core-query', 'compiled', '--lake', lake]
            command(unit['id'] + '-emit', [python, ROOT / 'surface/vive', 'emit-core-export', base / 'source.vive', '--entry', 'run',
                    '--calls', unit['style'], '--export-name', SYMBOL, '--output', source, '--map', directory / 'source-map.json', *options])
            generated = source.read_text()
            artifact = dict(id=unit['id'], shape={key: unit[key] for key in ('input_records', 'outputs', 'result')},
                generated_core=norm(generated), source_map=normalized(decode((directory / 'source-map.json').read_text())))
            report['subjects'].append(artifact); report['coverage']['core_units'] += 1
            require(command(unit['id'] + '-admit', [CORE / '.lake/build/bin/vive', 'check', source]).startswith('checked '), 'generated Core refusal')
            report['coverage']['core_admissions'] += 1
            artifact['snapshot'] = snapshot(unit['id'], source, '', plan, unit, generated)
            report['coverage']['declaration_snapshots'] += 1
            tape = reference_inputs(unit); path = directory / 'reference-inputs.json'
            path.write_text(json.dumps(tape) + '\n')
            artifact['reference_inputs'], artifact['reference_expected'] = tape, expected_reference(unit)
            report['source_execution'] = report['reference_execution'] = True
            actual = decode(command(unit['id'] + '-reference', [lake, 'env', 'lean', '--run', HERE / 'HostReference.lean', source, path], CORE))
            artifact['reference_actual'] = actual
            same(actual, artifact['reference_expected'], 'Reference observations differ from literal Source outcomes')
            report['coverage']['reference_observations'] += len(tape)
            rust = command(unit['id'] + '-export', [CORE / 'tools/rust_host.py', 'export', source, SYMBOL], CORE)
            require(bool(rust.strip()), 'empty generated Rust')
            artifact['generated_rust'] = rust; (directory / 'generated.rs').write_text(rust)
            observer = render_observer(unit); (directory / 'observer.rs').write_text(observer)
            artifact['observer'] = observer; report['coverage']['exports'] += 1
            for mode, flags in MODES.items():
                binary = directory / (mode + '.bin'); owned.append(binary)
                command(unit['id'] + '-' + mode + '-build', [rustc, '--edition=2021', '--target', target, *flags,
                        '-Dwarnings', directory / 'observer.rs', '-o', binary])
                report['coverage']['builds'] += 1
                for index, row in enumerate(unit['rows']):
                    report['native_execution'] = True
                    actual = decode(command(unit['id'] + '-' + mode + '-' + row['id'], [binary, index]))
                    expected = expected_native(row, unit)
                    report['observations'].append(dict(unit=unit['id'], mode=mode, id=row['id'],
                        inputs={key: row[key] for key in ('order', 'index') if key in row}, actual=actual, expected=expected))
                    same(actual, expected, 'native Source outcome/allocation/input differs from literal contract')
                    report['coverage']['native_observations'] += 1
            for name, text in unit['files'].items():
                require(not (base / name).is_symlink() and (base / name).read_text() == text, 'frozen Source input changed')
            unchanged(); save()
        for identity in ('ordering', 'controls'):
            source = ROOT / plan['providers'][identity]['source']
            after = snapshot(identity, source, '-after', plan)
            record = next(row for row in report['providers'] if row['id'] == identity)
            same(after, record['before'], 'provider snapshot changed during runtime qualification')
            record['after'] = after; report['coverage']['provider_snapshots'] += 1
        unchanged(); cleanup()
        report['coverage']['commands'] = len(report['commands'])
        report['status'] = NATIVE_PASSED
        report['validated'] = validate_report(normalized(report), plan, behavior, controls)
        save()
        print('PASS:15 Source cases/30 Core units/148 Reference/60 Rust builds/296 native observations; '
              'recovered ' + str(report['recovered_allocated_bytes']) + ' allocated bytes')
        return 0
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error)); save()
        if isinstance(error, (KeyboardInterrupt, SystemExit)):
            raise
        print('FAIL:', error, file=sys.stderr)
        return 1
    finally:
        cleanup()


if __name__ == '__main__':
    raise SystemExit(main())
