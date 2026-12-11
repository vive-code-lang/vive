#!/usr/bin/env python3
"""Replay frozen count iteration and explicit while controls; no tokenization."""
import argparse
from copy import deepcopy
from functools import cache
from importlib import import_module
import json
import os
from pathlib import Path
import posixpath
import re
import shutil
import stat
import sys

ROOT = Path(__file__).resolve().parents[3]
HERE = 'surface/tests/count-iteration/'
PACKET = 'd577ad32a0f678c57f13adcdbe1cf1fb5348cb1d'
CORRECTION = '5786c00c523fce38f30f35e211c01bfe0507ea26'
DEPENDENCY_REVIEW = 'acd628b19dab4bad81c7cfaf987d2c1243207505'
FREEZES = {HERE + name: PACKET for name in
           ('CONTRACT.md', 'cases.json', 'program.vive', 'rejections.json')}
FREEZES[HERE + 'corrections.json'] = CORRECTION
FREEZES[HERE + 'resource-dependency.json'] = DEPENDENCY_REVIEW
INITIALIZERS = tuple(path + '/__init__.py' for path in
                    ('surface', 'surface/tests', 'surface/tests/cross_layer',
                     'surface/tests/host-ordering', 'surface/tests/count-iteration'))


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


# Parent initializers execute before helpers. Refuse those unreviewed additions
# before importing, and verify the concrete modules actually selected afterward.
require(not any((ROOT / p).exists() or (ROOT / p).is_symlink()
                for p in INITIALIZERS), 'unreviewed package initializer')
sys.path.insert(0, str(ROOT))
processes = import_module('surface.tests.cross_layer.processes')
native = import_module('surface.tests.host-ordering.run_native')
transport = import_module('surface.tests.host-ordering.check_core')
HELPERS = {processes: 'surface/tests/cross_layer/processes.py',
           native: 'surface/tests/host-ordering/run_native.py',
           transport: 'surface/tests/host-ordering/check_core.py',
           native.evidence: 'surface/tests/host-ordering/evidence.py'}
for helper, expected in HELPERS.items():
    require(Path(helper.__file__).resolve() == ROOT / expected, 'wrong helper import origin')
run_process = processes.run_process
DEPENDENCIES = ('core', 'surface/compiler', 'surface/tools', 'surface/vive',
                *HELPERS.values(), 'surface/tests/host-ordering/HostReference.lean',
                'surface/tests/resources', HERE, *INITIALIZERS)
STYLES = ('inline', 'shared')
MODES = {'O0': ['-C', 'opt-level=0'], 'O2': ['-C', 'opt-level=2']}
NATIVE_ENV = dict(RUSTUP_AUTO_INSTALL='0', RUST_MIN_STACK='16777216')
SYMBOL = 'surface_export'
PASSED = 'passed-count-iteration60-and-explicit-while'
LIMITS = ('Finite frozen scalar/host histories only. MAX32 returns on its first trip; '
          'no final-MAX32 latch or effectful endpoint call trace is checked. No resource/span '
          'admission, native theorem, timing, binary-size, token or whole-agent claim. '
          'Scalar Reference uses the existing compiled word-entry CLI and checks only its '
          'ordinary status/result; it does not expose allocation or owner counters. Host '
          'Reference uses the retained HostReference tape observer with its distinct fields. '
          'Rust compilation explicitly uses RUST_MIN_STACK=16777216 after the retained '
          'parser-stack overflow; default-stack compilation is not qualified. '
          'Host construction, allocation observation and native rendering remain trusted.')


def git_read(*argv):
    result = run_process(['git', *argv], cwd=ROOT, timeout=30)
    require(result.returncode == 0 and not result.stderr, 'cannot read immutable Git evidence')
    return result.stdout


@cache
def frozen_text(revision, path):
    return git_read('show', revision + ':' + path)


def frozen(path):
    require(path in FREEZES, 'unregistered frozen packet input')
    return frozen_text(FREEZES[path], path)


def contracts():
    packet = decode(frozen(HERE + 'cases.json'))
    correction = decode(frozen(HERE + 'corrections.json'))
    refusals = decode(frozen(HERE + 'rejections.json'))
    migration = decode(frozen(HERE + 'resource-dependency.json'))
    dependency = migration['dependency']
    before = frozen_text(dependency['original_revision'], dependency['path'])
    after = frozen_text(dependency['reviewed_revision'], dependency['path'])
    marker = 'import storage\n\n'
    require(before.startswith(marker), 'resource dependency lacks the reviewed legacy marker')
    same(before[len(marker):], after, 'resource dependency migration changes procedure bodies')
    require(len(packet['cases']) == 45 and len(packet['additional_programs']) == 6
            and len(refusals['cases']) == 35, 'changed frozen cohort')
    original = next(row for row in packet['additional_programs']
                    if row['id'] == correction['replace_program_id'])
    same(correction['deferred_original_division_rows'], original['observations'][3:],
         'original division predictions were lost')
    same(correction['observations'][:3], original['observations'][:3],
         'original addition answers changed')
    result = dict(packet=packet, correction=correction, refusals=refusals,
                  resource_dependency=migration,
                  source=frozen(HERE + 'program.vive'))
    rows = contexts(result)
    require(len(rows) == 18 and len(units(result)) == 40, 'changed runtime grouping')
    require(sum(len(row['rows']) for row in rows) == 120, 'changed effective literal count')
    for context in rows:
        for row in context['rows']:
            answer = row['expected']
            require(type(answer['ok']) is bool and answer['fault'] is None
                    and type(answer['words']) is list and all(type(word) is int and
                    0 <= word < 2**64 for word in answer['words']), 'bad frozen literal')
            require(len(answer['words']) == (context['outputs'] if answer['ok'] else 0),
                    'wrong frozen public result width')
    return result


def contexts(f):
    """Expand only authored source variants and literals, never compiler output."""
    packet, correction = f['packet'], f['correction']
    programs = [dict(id='main', files={'source.vive': f['source']},
                     control_files={'source.vive': packet['control']['text']},
                     observations=packet['cases']),
                *[dict(row, **{key: deepcopy(correction[key]) for key in
                    ('files', 'control_files', 'observations')})
                  if row['id'] == correction['replace_program_id'] else deepcopy(row)
                  for row in packet['additional_programs']]]
    result = []
    for program in programs:
        for treatment, key in (('candidate', 'files'), ('while', 'control_files')):
            result.append(dict(id=program['id'] + '-' + treatment, program=program['id'],
                treatment=treatment, files=deepcopy(program[key]),
                rows=deepcopy(program['observations']), host=False, provider=None, outputs=1))
    host = packet['host_diagnostic']
    for group in ('original', host['mutation']['id']):
        for treatment, key in (('candidate', 'files'), ('while', 'control_files')):
            result.append(dict(id='host-' + group + '-' + treatment,
                program='host-' + group, treatment=treatment, files=deepcopy(host[key]),
                rows=[dict(deepcopy(row), entry='run') for row in host['observations']
                      if row['provider'] == group], host=True, provider=group, outputs=2))
    return result


def context_units(context):
    return [dict(context=context['id'], id=context['id'] + '-' + entry + '-' + style,
                 entry=entry, style=style, host=context['host'], outputs=context['outputs'],
                 provider=context['provider'], rows=[deepcopy(row) for row in context['rows']
                                                     if row['entry'] == entry])
            for entry in dict.fromkeys(row['entry'] for row in context['rows'])
            for style in STYLES]


def units(f):
    return [item for context in contexts(f) for item in context_units(context)]


def reference_inputs(item):
    return [dict(id=row['id'], procedure=SYMBOL, inputs=[transport.host_order(row['order'])]
                 if item['host'] else [dict(kind='word', value=value) for value in row['inputs']])
            for row in item['rows']]


def reference_expected(item):
    require(item['host'], 'host Reference counter fields do not describe the scalar CLI')
    return [dict(id=row['id'], **deepcopy(row['expected']), allocations=0, owners_created=0,
                 owners_released=[], elements_held=0, byte_regions=transport.text_regions(tape['inputs']))
            for row, tape in zip(item['rows'], reference_inputs(item))]


def reference_word_expected(row):
    answer = row['expected']
    require(answer['fault'] is None and len(answer['words']) == (1 if answer['ok'] else 0),
            'invalid frozen scalar Reference contract')
    return dict(status='ok' if answer['ok'] else 'err',
                result=answer['words'][0] if answer['ok'] else None)


def native_expected(row):
    return dict(ok=row['expected']['ok'], words=deepcopy(row['expected']['words']),
                allocations=dict(alloc=0, alloc_zeroed=0, realloc=0, dealloc=0), unchanged_input=True)


def render_observer(item):
    """Render only input values and the separately authored scalar/host ABI."""
    if item['host']:
        return native.render_observer(dict(input_records=['Order'], capture=True,
                                           result_carrier='Option<(u64,u64)>'), item['rows'])
    arity = len(item['rows'][0]['inputs'])
    require(all(len(row['inputs']) == arity for row in item['rows']), 'mixed scalar ABI')
    names = ['a' + str(i) for i in range(arity)]
    tuple_type = '(' + ','.join(['u64'] * arity) + (',' if arity == 1 else '') + ')'
    tuple_names = '(' + ','.join(names) + (',' if arity == 1 else '') + ')'
    replacements = dict(INPUT_TYPE=tuple_type, ROW_COUNT=str(len(item['rows'])),
        INPUT_ROWS='\n'.join('        ' + str(i) + ' => (' +
            ','.join(str(value) + 'u64' for value in row['inputs']) +
            (',' if arity == 1 else '') + '),' for i, row in enumerate(item['rows'])),
        CARRIER='Option<u64>', PARAMETER_DECLARATIONS=','.join(name + ': u64' for name in names),
        PARAMETER_NAMES=','.join(names), ARGUMENT_TYPES=','.join(['u64'] * arity),
        SETUP='    let ' + tuple_names + ' = input(selected);\n    let before = ' + tuple_names + ';',
        ARGUMENTS=','.join('std::hint::black_box(' + name + ')' for name in names),
        UNCHANGED=tuple_names + ' == before', PUBLISH='''    match result {
        Some(value) => publish(true,Some(value),None,counts,unchanged),
        None => publish(false,None,None,counts,unchanged),
    }''')
    text = native.RUST_OBSERVER
    start = text.index('#[derive(Clone,Debug,PartialEq,Eq)]')
    text = text[:start] + text[text.index('struct CountingAllocator;'):]
    text = text.replace('generated::evaluate::<Binding>', 'generated::evaluate')
    for key, value in replacements.items():
        text = text.replace('@' + key + '@', value)
    require('@' not in text, 'unexpanded scalar observer')
    return text


def check_declaration(interface, item):
    matches = [row for row in interface['procedures'] if row['name'] == SYMBOL]
    require(len(matches) == 1, 'missing or ambiguous checked export')
    proc = matches[0]
    require(all(not proc[key] for key in ('params', 'keyParams', 'orderParams')), 'generic export')
    input_types = ([dict(kind='host-record', name='Order')] if item['host'] else
                   [dict(kind='word')] * len(item['rows'][0]['inputs']))
    expected = [dict(ty=ty, entry=True, ok=True, err=True) for ty in input_types]
    expected += [dict(ty=dict(kind='word'), entry=False, ok=True, err=False)] * item['outputs']
    same([{key: formal[key] for key in ('ty', 'entry', 'ok', 'err')}
          for formal in proc['formals']], expected, 'wrong independently authored export ABI')
    # Independently reviewed emitter headers differ here: inline scalar roots
    # spell val; shared scalar roots use ordinary live word formals and copy
    # them into Source locals. Both styles explicitly retain incoming hosts.
    marked = item['host'] or item['style'] == 'inline'
    require(all(formal.get('valueInput') is True if marked else
                formal.get('valueInput') is None or formal.get('valueInput') is False
                for formal in proc['formals'][:len(input_types)]),
            'entry value-input marker differs from its reviewed declaration style')
    require(all(formal.get('valueInput') is None or formal.get('valueInput') is False
                for formal in proc['formals'][len(input_types):]),
            'fresh output became a value input')
    require(all(formal.get(key) is None for formal in proc['formals']
                for key in ('loanFrom', 'loanFromAny', 'pairedFrom')), 'unexpected export dependency')
    if item['host']:
        nominals = {row['name']: row for row in interface['nominals']}
        for schema in native.HOST_SCHEMA:
            row = nominals[schema['name']]
            require(row.get('hostView') is True, 'host authority marker missing')
            same(row['fields'], schema['fields'], 'host field contract changed')


def provider_files(f, relative, *, verify_worktree=False):
    host = f['packet']['host_diagnostic']
    spec = host['provider']
    original = frozen_text(spec['revision'], spec['path'])
    if verify_worktree:
        same(frozen_text(spec['host_revision'], spec['host_path']),
             (ROOT / spec['host_path']).read_text(), 'frozen host source changed')
    old = 'import ../../../../core/bench/defradb-ordering/host.vive\n'
    require(original.count(old) == 1, 'ambiguous original provider import')
    result = []
    for group in ('original', host['mutation']['id']):
        directory = relative + '/providers/' + group
        text = original.replace(old, 'import ' + posixpath.relpath(spec['host_path'], directory) + '\n', 1)
        if group != 'original':
            pattern = re.compile(r'(proc host_order_count\b[^\n]*\n).*?(?=^end\n)', re.M | re.S)
            text, count = pattern.subn(lambda match: match[1] + host['mutation']['replacement_body'], text)
            require(count == 1, 'ambiguous count diagnostic mutation')
        result.append(dict(id=group, path='$RUN_ROOT/providers/' + group + '/provider.vive', text=text))
    resource = next(row['provider'] for row in f['refusals']['cases']
                    if row['id'] == 'resource-composition')
    original = frozen_text(resource['revision'], resource['path'])
    old = 'import ../exit-policy-foreign.vive\n'
    require(original.count(old) == 1, 'ambiguous resource provider import')
    target = 'surface/tests/resources/exit-policy-foreign.vive'
    if verify_worktree:
        reviewed = f['resource_dependency']['dependency']
        same(target, reviewed['path'], 'resource dependency selected another path')
        same(frozen_text(reviewed['reviewed_revision'], target), (ROOT / target).read_text(),
             'resource provider dependency changed')
    result.append(dict(id='resource', path='$RUN_ROOT/providers/resource/provider.vive',
        text=original.replace(old, 'import ' + posixpath.relpath(target, relative + '/providers/resource') + '\n', 1)))
    return result


def refusals(f):
    return [*deepcopy(f['refusals']['cases']), *deepcopy(f['correction']['division_admission_controls'])]


def obligations(tools, f, *, native=False):
    specs = []
    def add(label, argv, kind, *, cwd='$VIVE_ROOT', **facts):
        argv = interface_command(argv, native=native)
        specs.append(dict(label=label, argv=argv, kind=kind, cwd=cwd,
                          timeout=300 if kind == 'build' else 180, **facts))
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'lean', cwd='$VIVE_ROOT/core')
    add('rustc-version', [tools['rustc'], '-vV'], 'rust-version')
    add('rustc-cfg', [tools['rustc'], '--print', 'cfg', '--target', tools['target']], 'rust-cfg')
    for provider in ('original', 'count-two-on-empty', 'resource'):
        path = '$RUN_ROOT/providers/' + provider + '/provider.vive'
        add(provider + '-provider-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', path], 'admit')
        add(provider + '-provider-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', path],
            'provider', provider=provider)
    for context in contexts(f):
        source = '$RUN_ROOT/sources/' + context['id'] + '/source.vive'
        options = library_options(tools, context['provider'])
        command = [tools['python'], '$VIVE_ROOT/surface/vive']
        add(context['id'] + '-check', [*command, 'check', source, *options], 'check', context=context)
        add(context['id'] + '-api', [*command, 'api', source, *options], 'api', context=context)
        for entry in dict.fromkeys(row['entry'] for row in context['rows']):
            add(context['id'] + '-api-' + entry, [*command, 'api', source, '--entry', entry, *options],
                'api', context=context, entry=entry)
        for item in context_units(context):
            directory = '$RUN_ROOT/' + item['id']
            generated = directory + '/generated.vive'
            add(item['id'] + '-emit', [*command, 'emit-core-export', source, '--entry', item['entry'],
                '--calls', item['style'], '--export-name', SYMBOL, '--output', generated,
                '--map', directory + '/source-map.json', *options], 'emit', unit=item)
            add(item['id'] + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', generated], 'admit', unit=item)
            add(item['id'] + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', generated],
                'snapshot', unit=item)
            if item['host']:
                add(item['id'] + '-reference', [tools['lake'], 'env', 'lean', '--run',
                    '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', generated,
                    directory + '/inputs.json'], 'reference', unit=item, prepare_tape=True,
                    cwd='$VIVE_ROOT/core')
            else:
                for index, row in enumerate(item['rows']):
                    add(item['id'] + '-reference-' + row['id'],
                        ['$VIVE_ROOT/core/.lake/build/bin/vive', 'run', generated,
                         SYMBOL, *map(str, row['inputs'])], 'reference-word', unit=item,
                        row=row, prepare_tape=index == 0)
            add(item['id'] + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', generated, SYMBOL],
                'export', unit=item, cwd='$VIVE_ROOT/core')
            for mode, flags in MODES.items():
                binary = directory + '/' + mode + '.bin'
                add(item['id'] + '-' + mode + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'],
                    *flags, '-Dwarnings', directory + '/observer.rs', '-o', binary], 'build', unit=item)
                for index, row in enumerate(item['rows']):
                    add(item['id'] + '-' + mode + '-' + row['id'], [binary, str(index)], 'native',
                        unit=item, row=row, retire_after=index == len(item['rows']) - 1)
    for row in refusals(f):
        source = '$RUN_ROOT/refusals/' + row['id'] + '/source.vive'
        if row['id'] == 'raw-profile':
            script = ("from pathlib import Path; import sys; from surface.compiler.checking import Checked; "
                      "from surface.compiler.model import Diagnostic; "
                      "exec(\"try:\\n Checked(Path(sys.argv[1]).read_text())\\nexcept Diagnostic as error:\\n "
                      " print(error.code); raise SystemExit(2)\")")
            argv = [tools['python'], '-c', script, source]
        else:
            provider = ('resource' if row.get('provider', {}).get('path', '').endswith('owned/library.vive')
                        else 'original' if row.get('provider') else None)
            argv = [tools['python'], '$VIVE_ROOT/surface/vive', 'check', source, *library_options(tools, provider)]
        add('refusal-' + row['id'], argv, 'refusal', refusal=row)
    for provider in ('original', 'count-two-on-empty', 'resource'):
        path = '$RUN_ROOT/providers/' + provider + '/provider.vive'
        add(provider + '-provider-admit-after', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', path], 'admit')
        add(provider + '-provider-snapshot-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', path],
            'provider', provider=provider)
    return specs


def library_options(tools, provider):
    return (['--core-library', '$RUN_ROOT/providers/' + provider + '/provider.vive',
             '--core-query', 'compiled', '--lake', tools['lake']] if provider else [])


def provider_sources(f, fixtures, provider):
    fixture = next(row for row in fixtures if row['id'] == provider)
    host = f['packet']['host_diagnostic']['provider']
    path, revision = ((host['host_path'], host['host_revision']) if provider != 'resource'
                      else (f['resource_dependency']['dependency']['path'],
                            f['resource_dependency']['dependency']['reviewed_revision']))
    return [[fixture['path'], fixture['text']],
            ['$VIVE_ROOT/' + path, frozen_text(revision, path)]]


def validate_actor(spec, row, f, artifact, apis):
    kind = spec['kind']
    if kind == 'refusal':
        require(row['returncode'] == 2, 'refusal did not return the diagnostic status')
        if spec['refusal']['id'] == 'raw-profile':
            require(row['stderr'] == '', 'raw diagnostic was not caught')
            actual = row['stdout'].strip()
        else:
            require(row['stdout'] == '', 'refusal emitted an admitted response')
            actual = decode(row['stderr'])['diagnostic']['code']
        same(actual, spec['refusal']['expected']['code'], 'wrong frozen refusal')
        return
    require(row['returncode'] == 0 and not row['stderr'], 'actor failed: ' + spec['label'])
    text = row['stdout']
    if kind == 'admit':
        require(text.startswith('checked '), 'missing actual Core admission')
    elif kind == 'lean':
        require('Lean' in text and 'version' in text, 'missing actual Lean version')
    elif kind == 'rust-version':
        require(text.startswith('rustc ') and '\nhost: ' in text, 'missing actual Rust version')
    elif kind == 'rust-cfg':
        require('target_pointer_width="64"' in text, 'unsupported native pointer width')
    elif kind == 'check':
        data = decode(text)
        same(data['status'], 'checked', 'Source check did not admit')
        same(data['profile'], 'scalar-0-readonly-host' if spec['context']['host'] else 'scalar-0',
             'Source check profile changed')
        same(data['core_admission'], 'not-run', 'Source check changed its scope')
    elif kind == 'api':
        data = decode(text); context = spec['context']; entry = spec.get('entry')
        apis[(context['id'], entry)] = data
        if context['program'] == 'main':
            expected = (f['packet']['public_contract']['selected_legacy_APIs'][entry] if entry
                        else f['packet']['public_contract']['full_legacy_API'])
            same(data, expected, 'frozen main API changed')
        if context['treatment'] == 'while':
            same(data, apis[(context['program'] + '-candidate', entry)], 'candidate/while API differs')
    elif kind == 'snapshot':
        data = decode(text)
        require(data['version'] == 1 and data['sources'], 'invalid checked source snapshot')
        same(data['entry'], '$RUN_ROOT/' + spec['unit']['id'] + '/generated.vive',
             'snapshot selected another generated entry')
        check_declaration(data['interface'], spec['unit'])
        same(data['sources'][0], [data['entry'], artifact['core']], 'Core snapshot text changed')
    elif kind == 'provider':
        data = decode(text)
        require(data['version'] == 1 and data['sources'], 'invalid provider snapshot')
        require(data['entry'] == '$RUN_ROOT/providers/' + spec['provider'] + '/provider.vive',
                'provider snapshot selected another entry')
    elif kind == 'reference':
        same(decode(text), reference_expected(spec['unit']), 'Reference differs from frozen literals')
    elif kind == 'reference-word':
        same(decode(text), reference_word_expected(spec['row']), 'scalar Reference differs from frozen literal')
    elif kind == 'export':
        require('pub fn evaluate' in text and text.strip(), 'missing actual native Rust export')
    elif kind == 'native':
        same(decode(text), native_expected(spec['row']), 'native differs from frozen literals')


def active_consumers(path):
    result = []
    for proc in Path('/proc').iterdir():
        if not proc.name.isdigit():
            continue
        try:
            if (proc / 'exe').resolve() == path:
                result.append(int(proc.name)); continue
            argv = (proc / 'cmdline').read_bytes().split(b'\0')
            if argv and b'rustc' in Path(os.fsdecode(argv[0])).name.encode() and os.fsencode(path) in argv:
                result.append(int(proc.name))
        except (OSError, RuntimeError):
            pass
    return result


def validate_report(data, f=None):
    """Check the sealed receipt against frozen literals and the exact actor plan."""
    f = contracts() if f is None else f
    same(data['status'], PASSED, 'not a complete count-iteration receipt')
    for key in ('source_revision', 'core_tools_built_from'):
        require(re.fullmatch('[0-9a-f]{40}', data[key]) is not None, 'missing immutable source/tool revision')
    same(data['contracts'], f, 'changed frozen contracts in receipt')
    same(data['freezes'], [dict(path=path, revision=pin) for path, pin in FREEZES.items()], 'changed source freezes')
    same(data['fixtures'], provider_files(f, data['artifacts_relative']), 'changed provider source or mutation')
    same(data['environment'], dict(VIVE_LOOP_PROFILE=None, **NATIVE_ENV), 'changed execution environment')
    require(all(data[key] is True for key in ('source_execution', 'reference_execution', 'native_execution')),
            'runtime phase skipped')
    require(data['failures'] == [] and not data.get('cleanup_errors') and data['remaining_outputs'] == [],
            'failed or incomplete native cleanup')
    specs = obligations(data['tools'], f, native=data.get('native_backend') == 'c')
    require(len(specs) == len(data['commands']) == 1064, 'missing or duplicate actor')
    same(data['coverage'], dict(contexts=18, units=40, distinct_histories=60, Reference=240,
        scalar_Reference_processes=228, host_Reference_processes=8,
        native=480, builds=80, refusals=37, actors=1064), 'changed finite cohort')
    same(sorted(data['source_objects']), sorted(set(DEPENDENCIES) - set(INITIALIZERS)), 'missing execution source objects')
    names = [data['source_revision'] + ':' + path for path in data['source_objects']]
    objects = git_read('rev-parse', *names).splitlines()
    for path, oid in zip(data['source_objects'], objects, strict=True):
        same(oid, data['source_objects'][path], 'wrong recorded execution source object: ' + path)
    same(git_read('diff', data['core_tools_built_from'], data['source_revision'], '--', 'core'), '',
         'actual tool build differs from guarded Core')
    guards = data['git_commands']
    for row in guards:
        require(type(row.get('returncode')) is int and row['returncode'] == 0 and row['stderr'] == '',
                'failed or unfinished Git guard')
    def checked_guard(index):
        require(type(index) is int and index >= 2 and index <= len(guards), 'missing actor guard')
        head, status = guards[index - 2:index]
        same(head['argv'], ['git', 'rev-parse', 'HEAD'], 'wrong HEAD guard command')
        same(head['cwd'], '$VIVE_ROOT', 'HEAD guard ran outside the repository')
        same(head['stdout'].strip(), data['source_revision'], 'HEAD changed during replay')
        same(status['argv'], ['git', 'status', '--porcelain', '--', *DEPENDENCIES], 'wrong dependency guard command')
        same(status['cwd'], '$VIVE_ROOT', 'status guard ran outside the repository')
        same(status['stdout'], '', 'dirty execution inputs')
    artifacts = {row['id']: row for row in data['artifacts']}
    require(len(artifacts) == len(data['artifacts']) == 40, 'missing or duplicate emitted artifact')
    files = {row['path']: row for row in data['files']}
    require(len(files) == len(data['files']) and all(row['mode'] == '0644' for row in files.values()),
            'duplicate or wrong-mode retained file')
    expected_paths = {provider['path'] for provider in data['fixtures']}
    expected_paths.update('$RUN_ROOT/sources/' + context['id'] + '/' + name
                          for context in contexts(f) for name in context['files'])
    expected_paths.update('$RUN_ROOT/refusals/' + refusal['id'] + '/' + name
                          for refusal in refusals(f) for name in refusal['files'])
    expected_paths.update('$RUN_ROOT/' + item['id'] + '/' + name for item in units(f)
                          for name in ('generated.vive', 'source-map.json', 'inputs.json',
                                       'generated.rs', 'observer.rs'))
    same(sorted(files), sorted(expected_paths), 'changed retained file inventory')
    for provider in data['fixtures']:
        same(files[provider['path']]['text'], provider['text'], 'offered provider differs from frozen mutation')
    for context in contexts(f):
        for name, text in context['files'].items():
            same(files['$RUN_ROOT/sources/' + context['id'] + '/' + name]['text'], text,
                 'changed offered Source file')
    for refusal in refusals(f):
        for name, text in refusal['files'].items():
            same(files['$RUN_ROOT/refusals/' + refusal['id'] + '/' + name]['text'], text,
                 'changed refused Source file')
    apis, previous_guard = {}, 0
    for spec, row in zip(specs, data['commands']):
        for key in ('label', 'argv', 'cwd'):
            same(row[key], spec[key], 'wrong actor ' + key)
        require('outcome' not in row and type(row.get('returncode')) is int and
                type(row.get('stdout')) is str and type(row.get('stderr')) is str, 'unfinished actor')
        checked_guard(row['guard_before']); checked_guard(row['guard_after'])
        require(row['guard_after'] > row['guard_before'] > previous_guard,
                'actor guards not ordered or reused')
        previous_guard = row['guard_after']
        item = spec.get('unit'); artifact = artifacts[item['id']] if item else None
        validate_actor(spec, row, f, artifact, apis)
        if item:
            prefix = '$RUN_ROOT/' + item['id'] + '/'
            if spec['kind'] == 'emit':
                same(files[prefix + 'generated.vive']['text'], artifact['core'], 'changed emitted Core file')
                same(decode(files[prefix + 'source-map.json']['text']), artifact['map'], 'changed source map')
                same(decode(files[prefix + 'inputs.json']['text']), reference_inputs(item), 'changed Reference input tape')
                same(files[prefix + 'observer.rs']['text'], render_observer(item), 'changed native observer')
            elif spec['kind'] == 'snapshot':
                sources = [[prefix + 'generated.vive', artifact['core']]]
                if item['host']:
                    sources.extend(provider_sources(f, data['fixtures'], item['provider']))
                same(decode(row['stdout'])['sources'], sources,
                     'generated snapshot source closure differs')
            elif spec['kind'] == 'export':
                same(files[prefix + 'generated.rs']['text'], row['stdout'], 'native export/file mismatch')
                same(artifact['rust'], row['stdout'], 'retained native export changed')
        elif spec['kind'] == 'provider':
            sources = provider_sources(f, data['fixtures'], spec['provider'])
            same(decode(row['stdout'])['sources'], sources, 'provider snapshot source closure differs')
    retired = data['cleanup']
    expected = [(spec['argv'][0], spec['label']) for spec in specs if spec.get('retire_after')]
    same([(row['path'], row['after_label']) for row in retired], expected, 'wrong native retirement cohort')
    for row in retired:
        require(row['active_consumers'] == [] and row['removed'] is True and row['absent_after'] is True
                and type(row['recovered_allocated_bytes']) is int and row['recovered_allocated_bytes'] >= 0
                and type(row['recovered_bytes']) is int and row['recovered_bytes'] >= 0,
                'unsafe or incomplete owned-output retirement')
    same(data['recovered_allocated_bytes'], sum(row['recovered_allocated_bytes'] for row in retired),
         'wrong retired allocated bytes')
    same(data['recovered_bytes'], sum(row['recovered_bytes'] for row in retired), 'wrong retired logical bytes')
    return deepcopy(data['coverage'])


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--rustc', default='rustc')
    args = parser.parse_args(argv)
    for revision in (args.source_revision, args.core_tools_built_from):
        require(re.fullmatch('[0-9a-f]{40}', revision) is not None, 'supply a complete actual revision')
    out = args.artifacts.absolute()
    require(out.resolve() == out and out.is_relative_to(ROOT / '.local') and out != ROOT / '.local',
            'use a fresh canonical ignored .local directory')
    out.mkdir(parents=True, mode=0o700, exist_ok=False)
    report = dict(native_backend="c", format='surface-count-iteration-runtime-1', status='running',
        source_revision=args.source_revision, core_tools_built_from=args.core_tools_built_from,
        artifacts_relative=out.relative_to(ROOT).as_posix(), commands=[], git_commands=[],
        artifacts=[], files=[], cleanup=[], failures=[], limits=LIMITS,
        source_execution=False, reference_execution=False, native_execution=False,
        environment=dict(VIVE_LOOP_PROFILE=os.environ.get('VIVE_LOOP_PROFILE'), **NATIVE_ENV))
    owned, protected, apis, artifacts = [], {}, {}, {}
    env = {**os.environ, **NATIVE_ENV}

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        target = out / 'report.tmp'
        # Frequent atomic checkpoints use the C JSON encoder. Indentation made
        # repeated serialization dominate the replay; decoded evidence is equal.
        target.write_text(norm(json.dumps(report, separators=(',', ':'))) + '\n')
        target.replace(out / 'report.json')

    def git(*arguments):
        row = dict(argv=['git', *arguments], cwd='$VIVE_ROOT')
        report['git_commands'].append(row); save()
        try:
            result = run_process(row['argv'], cwd=ROOT, timeout=30)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''),
                       stderr=norm(getattr(error, 'stderr', '') or '')); save(); raise
        row.update(returncode=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)); save()
        require(result.returncode == 0 and not result.stderr, 'Git prerequisite failed')
        return result.stdout

    def guard():
        same(git('rev-parse', 'HEAD').strip(), args.source_revision, 'HEAD changed during replay')
        same(git('status', '--porcelain', '--', *DEPENDENCIES), '', 'dirty guarded execution input')
        require(not any((ROOT / p).exists() or (ROOT / p).is_symlink() for p in INITIALIZERS),
                'package initializer appeared')
        for path, expected in protected.items():
            info = path.lstat()
            require(stat.S_ISREG(info.st_mode) and path.resolve() == path
                    and stat.S_IMODE(info.st_mode) == 0o644, 'protected file kind/mode changed')
            same(path.read_text(), expected, 'protected source or artifact changed')

    def write_new(path, text):
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open('x', encoding='utf-8', newline='') as stream:
            stream.write(text)
        path.chmod(0o644); protected[path] = text
        report['files'].append(dict(path=norm(path), text=norm(text), mode='0644'))

    def retire(path, label):
        require(path in owned and path.parent.is_relative_to(out), 'unknown output retirement')
        consumers = active_consumers(path)
        row = dict(path=norm(path), after_label=label, active_consumers=consumers, removed=False,
                   absent_after=False, recovered_bytes=0, recovered_allocated_bytes=0)
        report['cleanup'].append(row); save()
        require(not consumers, 'owned native output still has active consumers')
        if path.exists() or path.is_symlink():
            info = path.lstat()
            require(stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid(), 'unexpected owned output kind/owner')
            row.update(recovered_bytes=info.st_size, recovered_allocated_bytes=info.st_blocks * 512)
            path.unlink()
        row.update(removed=True, absent_after=not path.exists() and not path.is_symlink()); save()

    def actor(spec, f):
        guard()
        before = len(report['git_commands'])
        values = [str(value).replace('$RUN_ROOT', str(out)).replace('$VIVE_ROOT', str(ROOT))
                  for value in spec['argv']]
        cwd = spec['cwd'].replace('$VIVE_ROOT', str(ROOT))
        item, artifact = spec.get('unit'), None
        if item:
            directory = out / item['id']
            if spec['kind'] == 'emit':
                directory.mkdir(); artifact = dict(id=item['id'])
                artifacts[item['id']] = artifact; report['artifacts'].append(artifact)
            else:
                artifact = artifacts[item['id']]
            if spec.get('prepare_tape'):
                write_new(directory / 'inputs.json', json.dumps(reference_inputs(item)) + '\n')
            if spec['kind'] in ('reference', 'reference-word'):
                report['source_execution'] = report['reference_execution'] = True
            if spec['kind'] == 'build':
                owned.append(Path(values[-1]))
            if spec['kind'] == 'native':
                report['native_execution'] = True
        row = dict(label=spec['label'], argv=spec['argv'], cwd=spec['cwd'], outcome='attempted',
                   guard_before=before)
        report['commands'].append(row); save()
        try:
            process = run_process(values, cwd=cwd, timeout=spec['timeout'], env=env)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=norm(getattr(error, 'stdout', '') or ''),
                       stderr=norm(getattr(error, 'stderr', '') or '')); save(); raise
        row.pop('outcome')
        row.update(returncode=process.returncode, stdout=norm(process.stdout), stderr=norm(process.stderr)); save()
        if item and spec['kind'] == 'emit' and process.returncode == 0:
            for name in ('generated.vive', 'source-map.json'):
                path = out / item['id'] / name
                info = path.lstat()
                require(stat.S_ISREG(info.st_mode) and path.resolve() == path
                        and stat.S_IMODE(info.st_mode) == 0o644, 'emitter output kind/mode changed')
                protected[path] = path.read_text()
                report['files'].append(dict(path=norm(path), text=norm(protected[path]), mode='0644'))
            artifact['core'] = norm(protected[out / item['id'] / 'generated.vive'])
            artifact['map'] = decode(norm(protected[out / item['id'] / 'source-map.json']))
        guard(); row['guard_after'] = len(report['git_commands']); save()
        validate_actor(spec, row, f, artifact, apis)
        if item and spec['kind'] == 'export':
            artifact.update(rust=row['stdout'], observer=render_observer(item))
            write_new(out / item['id'] / 'generated.rs', process.stdout)
            write_new(out / item['id'] / 'observer.rs', artifact['observer'])
        guard(); save()
        if spec['kind'] == 'native' and spec['retire_after']:
            retire(Path(values[0]), spec['label'])
        return row['stdout']

    save()
    try:
        require(report['environment']['VIVE_LOOP_PROFILE'] is None, 'unset VIVE_LOOP_PROFILE')
        guard()
        same(git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip(),
             args.core_tools_built_from, 'Core build pin resolved elsewhere')
        same(git('diff', args.core_tools_built_from, args.source_revision, '--', 'core'), '', 'actual Core tools are stale')
        same(git('check-ignore', report['artifacts_relative']).strip(), report['artifacts_relative'], 'output is not ignored')
        report['source_objects'] = {path: git('rev-parse', args.source_revision + ':' + path).strip()
                                    for path in DEPENDENCIES if path not in INITIALIZERS}
        f = contracts(); report['contracts'] = f
        report['freezes'] = [dict(path=path, revision=pin) for path, pin in FREEZES.items()]
        for path in FREEZES:
            same((ROOT / path).read_text(), frozen(path), 'frozen packet changed: ' + path)
        report['fixtures'] = provider_files(f, report['artifacts_relative'], verify_worktree=True)
        for provider in report['fixtures']:
            write_new(out / provider['path'].removeprefix('$RUN_ROOT/'), provider['text'])
        for context in contexts(f):
            for name, text in context['files'].items():
                write_new(out / 'sources' / context['id'] / name, text)
        for row in refusals(f):
            for name, text in row['files'].items():
                write_new(out / 'refusals' / row['id'] / name, text)
        paths = [shutil.which(str(value)) for value in (sys.executable, args.lake, args.rustc)]
        require(all(paths), 'required Python/Lake/Rust tools are unavailable')
        python, lake, rustc = map(lambda path: str(Path(path).absolute()), paths)
        tools = dict(python=norm(python), lake=norm(lake), rustc=norm(rustc), target='pending')
        report['tools'] = tools
        first = obligations(tools, f, native=True)
        actor(first[0], f)
        version = actor(first[1], f)
        targets = re.findall(r'^host: ([A-Za-z0-9_.-]+)$', version, re.M)
        require(len(targets) == 1, 'missing unique actual Rust host target')
        tools['target'] = targets[0]
        for spec in obligations(tools, f, native=True)[2:]:
            actor(spec, f)
        guard()
        report['coverage'] = dict(contexts=18, units=40, distinct_histories=60, Reference=240,
                                  scalar_Reference_processes=228, host_Reference_processes=8,
                                  native=480, builds=80, refusals=37, actors=len(report['commands']))
        # A crash before validation must leave an incomplete checkpoint, never
        # a durable pass that was only about to be checked.
        report['status'] = 'awaiting-count-iteration-validation'
    except BaseException as error:
        report['status'] = 'failed-count-iteration'
        report['failures'].append(dict(type=type(error).__name__, message=norm(error)))
        raise
    finally:
        for path in owned:
            if not any(row['path'] == norm(path) and row['removed'] for row in report['cleanup']):
                try:
                    retire(path, 'failure-cleanup')
                except BaseException as error:
                    report.setdefault('cleanup_errors', []).append(norm(error))
        report['remaining_outputs'] = [norm(path) for path in owned if path.exists() or path.is_symlink()]
        report['recovered_allocated_bytes'] = sum(row['recovered_allocated_bytes'] for row in report['cleanup'])
        report['recovered_bytes'] = sum(row['recovered_bytes'] for row in report['cleanup'])
        if report.get('cleanup_errors') or report['remaining_outputs']:
            report['status'] = 'failed-count-iteration-cleanup'
        save()
    try:
        proposed = decode((out / 'report.json').read_text())
        proposed['status'] = PASSED
        validate_report(proposed, f)
    except BaseException as error:
        report['status'] = 'failed-count-iteration-seal'
        report['failures'].append(dict(type=type(error).__name__, message=norm(error)))
        save(); raise
    report['status'] = PASSED
    save()
    print(json.dumps(dict(status=report['status'], coverage=report.get('coverage'),
                          recovered_allocated_bytes=report['recovered_allocated_bytes'])))
    return 0 if report['status'] == PASSED else 1


if __name__ == '__main__':
    raise SystemExit(main())
