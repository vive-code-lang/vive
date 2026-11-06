"""Frozen host tools actor program and retained-receipt validation.

No compiler runs here. Existing Git blob rules identify Source graphs, ordered
provider closures and combined edit revisions. Original canonical path bases
are non-secret origin metadata required by that existing protocol; normalized
labels are not anonymization. Literal answers come only from the tools packet.
"""
from copy import deepcopy
from functools import lru_cache
import hashlib
from importlib import import_module
import json
from pathlib import Path, PurePosixPath
import posixpath
import re

runtime = import_module('surface.tests.host-ordering.run_source_runtime')
targets = import_module('surface.tests.host-ordering.check_targets')
require, same, decode, unique = runtime.require, runtime.same, runtime.decode, runtime.unique
ROOT, HERE = runtime.ROOT, runtime.HERE
PLAN = 'surface/tests/host-ordering/tools-plan.json'
SOURCE = 'surface/tests/host-ordering/source-plan.json'
PROVIDER = 'surface/tests/host-ordering/provider.vive'
HOST = 'core/bench/defradb-ordering/host.vive'
CORRECTIONS = 'surface/tests/host-ordering/tools-corrections.json'
FREEZES = {PLAN: 'b4ef5fc0dc8a6f19250e2c9735440e23f8afb5b2', SOURCE: runtime.SOURCE_FREEZE,
           'surface/tests/host-ordering/behavior.json': runtime.FREEZES['surface/tests/host-ordering/behavior.json'],
           'surface/tests/host-ordering/provider-cases.json': runtime.FREEZES['surface/tests/host-ordering/provider-cases.json'],
           PROVIDER: runtime.SOURCE_FREEZE, HOST: runtime.SOURCE_FREEZE,
           CORRECTIONS: '307e40f16bcc9388e04245792d632355a9168e46'}
DEPENDENCIES = ('core', 'surface/compiler', 'surface/tools', 'surface/vive',
    'surface/tests/cross_layer/processes.py', PLAN, SOURCE, PROVIDER,
    'surface/tests/host-ordering/behavior.json', 'surface/tests/host-ordering/provider-cases.json',
    'surface/tests/host-ordering/HostReference.lean', 'surface/tests/host-ordering/check_core.py',
    'surface/tests/host-ordering/evidence.py', 'surface/tests/host-ordering/run_native.py', 'surface/tests/host-ordering/run_source_runtime.py',
    'surface/tests/host-ordering/check_targets.py', 'surface/tests/host-ordering/source_tools_evidence.py',
    'surface/tests/host-ordering/run_source_tools.py', CORRECTIONS)
PASSED = 'passed-Source-host-tools-edits-and-freshness'
COUNTS = dict(commands=204, core_admissions=18, snapshots=20, source_checks=6, source_apis=14,
              contexts=27, inspections=13, direct_inspections=4, successful_edits=2,
              stale_refusals=6, invalid_edit_refusals=2, provider_free_controls=3,
              schema_identity_controls=1, core_units=8, reference_observations=24,
              rust_exports=8, rust_builds=16, native_observations=48)


from surface.tests.cross_layer.native_commands import interface_command

@lru_cache(maxsize=7)
def frozen(path):
    require(path in FREEZES, 'unknown host tools freeze')
    return runtime.git_read('show', FREEZES[path] + ':' + path)


def contracts():
    return [decode(frozen(path)) for path in (PLAN, SOURCE, 'surface/tests/host-ordering/behavior.json',
                                             'surface/tests/host-ordering/provider-cases.json')]


def path_basis(value, relative):
    require(type(value) is dict and set(value) == {'repository', 'artifacts'}, 'wrong revision path bases')
    result = {}
    for key, parts in value.items():
        require(type(parts) is list and len(parts) > 1 and parts[0] == '/' and
                all(type(part) is str and part and '/' not in part and part not in ('.', '..') and '\x00' not in part
                    for part in parts[1:]), 'noncanonical original revision path components')
        result[key] = str(PurePosixPath(*parts))
    same(result['artifacts'], result['repository'] + '/' + relative, 'revision run basis is not the declared isolated run')
    return result


def expand(value, basis):
    return value.replace('$RUN_ROOT', basis['artifacts']).replace('$VIVE_ROOT', basis['repository'])


def localize_imports(text, name, relative):
    """Materialize reviewed symbolic imports as Core's relative .vive paths."""
    lines = []
    for line in text.splitlines(keepends=True):
        if not line.startswith('import $VIVE_ROOT/'):
            lines.append(line)
            continue
        target = line.removeprefix('import $VIVE_ROOT/').removesuffix('\n')
        path = PurePosixPath(target)
        require(target.endswith('.vive') and not any(c.isspace() for c in target) and
                not path.is_absolute() and path.as_posix() == target and
                all(part not in ('.', '..') for part in target.split('/')), 'ambiguous symbolic Core import')
        source = PurePosixPath('/vive') / relative / 'fixtures' / name
        resolved = PurePosixPath('/vive') / path
        lines.append('import ' + posixpath.relpath(resolved, source.parent) + ('\n' if line.endswith('\n') else ''))
    return ''.join(lines)


def blob(data):
    raw = data.encode('utf-8')
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def source_files(history, state):
    files = deepcopy(history['files'])
    if state == 'edited':
        path = history['edit_file']
        require(files[path].count(history['original_body']) == 1, 'ambiguous frozen Source body')
        files[path] = files[path].replace(history['original_body'], history['edited_body'], 1)
    return files


def source_revision(files, selected='source.vive'):
    if selected != 'source.vive' or len(files) == 1:
        return blob(files[selected])
    manifest = json.dumps(files, sort_keys=True, separators=(',', ':'), ensure_ascii=False)
    return blob('vive-module-source-graph-v1\0' + manifest)


def provider_revision(entry, sources, basis):
    manifest = dict(entry=expand(entry, basis), sources=[[expand(path, basis), expand(text, basis)] for path, text in sources])
    return blob('vive-core-provider-source-v1\0' + json.dumps(manifest, ensure_ascii=False, sort_keys=True, separators=(',', ':')))


def bound_revision(files, selected, entry, sources, basis):
    manifest = json.dumps([source_revision(files, selected), provider_revision(entry, sources, basis)], separators=(',', ':'))
    return blob('vive-provider-bound-edit-v1\0' + manifest)


def unit(history, state, style, behavior, providers):
    _, module, _, domain, high = runtime.CASE_SHAPES[history['source_case']]
    rows = []
    pools = {'behavior': {r['id']: r for r in behavior['cases']}, 'providers': {r['id']: r for r in providers['cases']}}
    for row in history['observations']:
        answer = row[state]
        require(answer['outcome'] in ('ok', 'err') and len(answer['payload']) == 1 and type(answer['payload'][0]) is int,
                'invalid frozen edited Source literal')
        same(answer['core'], dict(ok=True, words=[0 if answer['outcome'] == 'err' else 1, answer['payload'][0]]), 'wrong frozen named tag/payload')
        offered = pools[row['corpus']][row['id']]
        rows.append(dict(id=row['id'], order=deepcopy(offered['order']),
                         **({'index': deepcopy(offered['index'])} if 'index' in offered else {}),
                         source=dict(outcome=answer['outcome'], payload=answer['payload']), literal=deepcopy(answer['core'])))
    return dict(id=history['id'] + '/' + state + '/' + style, case=history['source_case'], module=module,
                input_records=history['shape']['incoming_roots'], input_names=history['shape']['input_names'],
                outputs=2, result='Reply', domain=domain, domain_high=high, rows=rows)


def reference_expected(item):
    offered = runtime.reference_inputs(item)
    return [dict(id=row['id'], **row['literal'], fault=None, allocations=0, owners_created=0, owners_released=[], elements_held=0,
                 byte_regions=runtime.transport.text_regions(value['inputs'])) for row, value in zip(item['rows'], offered)]


def native_expected(row):
    return dict(**row['literal'], allocations=dict(alloc=0, alloc_zeroed=0, realloc=0, dealloc=0), unchanged_input=True)


def api(history, source_plan, *, only=False, reordered=False):
    _, module, _, domain, high = runtime.CASE_SHAPES[history['source_case']]
    shape = dict(case=history['source_case'], module=module, result='Reply', domain=domain, domain_high=high,
                 input_records=history['shape']['incoming_roots'], input_names=history['shape']['input_names'])
    schema = deepcopy(source_plan)
    if reordered:
        schema['host_schema'][1]['fields'].reverse()
    result = runtime.expected_api(shape, schema)
    if only:
        contract = dict(profile='scalar-0-readonly-host', module='host_client', domains={},
                        functions={'only_order': dict(parameters=[['order', {'host': 'Order'}]], result='Bool', access={'order': 'view'})},
                        hosts=deepcopy(source_plan['host_schema'][:2]))
        result = dict(**contract, fingerprint=hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest())
    return result


def body(history, files, selected):
    if selected == 'only_order':
        return '{ return true; }'
    if selected == 'keep' or history['edit_file'] == 'source.vive':
        return history['edited_body'] if history['edited_body'] in files[history['edit_file']] else history['original_body']
    return '{\n  return host.keep(order, index);\n}'


def tree(files, basis):
    directories = {'.'}
    for name in files:
        directories.update(str(parent) for parent in PurePosixPath(name).parents if str(parent) != '.')
    result = []
    for name in directories:
        location = '$RUN_ROOT/fixtures' + ('' if name == '.' else '/' + name)
        result.append(dict(path=name, resolved=location, kind='directory', mode='0750'))
    for name, entry in files.items():
        row = dict(path=name, mode=entry['mode'], kind=entry['kind'])
        location = '$RUN_ROOT/fixtures/' + name
        if entry['kind'] == 'regular-file':
            row.update(resolved=location, hex=expand(entry['text'], basis).encode('utf-8').hex())
        else:
            target = str(PurePosixPath(name).parent / entry['target'])
            require(target in files and files[target]['kind'] == 'regular-file', 'unsupported modeled symlink target')
            row.update(target=entry['target'], resolved='$RUN_ROOT/fixtures/' + target)
        result.append(row)
    return sorted(result, key=lambda row: row['path'])


def actor_program(plan, source_plan, behavior, providers, tools, basis, *, native=False):
    """A deterministic input-only program: writes are explicit setup, not actors."""
    events, files = [], {}
    histories = plan['histories']
    same([h['id'] for h in histories], ['direct-error-body-edit', 'imported-helper-body-edit'], 'changed tools histories')
    relative = str(PurePosixPath(basis['artifacts']).relative_to(basis['repository']))
    for template in plan['provider_templates'].values():
        text = template['files']['core/provider.vive']
        same(sum(line.startswith('import $VIVE_ROOT/') for line in text.splitlines()), 1,
             'reviewed provider template must have exactly one symbolic repository import')
    original_provider = [['$VIVE_ROOT/' + PROVIDER, frozen(PROVIDER)], ['$VIVE_ROOT/' + HOST, frozen(HOST)]]
    original_ordering = [['$VIVE_ROOT/' + HOST, frozen(HOST)]]

    def write(name, text=None, target=None):
        if text is not None:
            text = localize_imports(text, name, relative)
        entry = dict(kind='symlink', mode='0777', target=target) if target is not None else dict(kind='regular-file', mode='0640', text=text)
        files[name] = entry
        events.append(dict(action='write', path=name, entry=deepcopy(entry)))

    def fixture(identity, history, provider_name=None):
        for name, text in history['files'].items(): write(identity + '/' + name, text)
        template = plan['provider_templates'][provider_name or history['provider_template']]
        for name, text in template['files'].items(): write(identity + '/' + name, text)
        entry = '$RUN_ROOT/fixtures/' + identity + '/core/provider.vive'
        closure = [[entry, files[identity + '/core/provider.vive']['text']], *(
            original_provider if (provider_name or history['provider_template']) == 'controls' else original_ordering)]
        return entry, closure

    def options(entry):
        return ['--core-library', entry, '--core-query', 'compiled', '--lake', tools['lake']]

    def command(label, argv, kind, *, code=0, cwd='$VIVE_ROOT', after=None, request=None, **facts):
        argv = interface_command(argv, native=native)
        before = deepcopy(files)
        if after is not None:
            files.update(deepcopy(after))
        events.append(dict(action='command', label=label, argv=argv, kind=kind, code=code, cwd=cwd,
                           before=before, after=deepcopy(files), request=deepcopy(request), **deepcopy(facts)))

    def provider(label, entry, closure, reordered=False, admit=True):
        if admit:
            command(label + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', entry], 'core-admit')
        command(label + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', entry], 'snapshot',
                provider_entry=entry, closure=closure, reordered=reordered)

    def inspect(label, identity, history, state_files, entry, closure, selected='run', target_file='source.vive', direct=False):
        source = '$RUN_ROOT/fixtures/' + identity + '/' + target_file
        facts = dict(history=history['id'], source_files=state_files, selected=selected, target_file=target_file,
                     provider_entry=entry, closure=closure)
        if direct:
            request = dict(source=source, entry=selected, provider=entry, lake=tools['lake'])
            command(label, [tools['python'], '$VIVE_ROOT/surface/tests/host-ordering/run_source_tools.py', '--observe-direct', '$RUN_ROOT/requests/' + label + '.json'],
                    'direct-inspect', request=request, **facts)
        else:
            command(label, [tools['python'], '$VIVE_ROOT/surface/vive', 'edit', 'inspect', source, '--entry', selected, *options(entry)], 'inspect', **facts)

    def context(label, identity, history, state_files, entry, selected='run', format='source', reordered=False):
        command(label, [tools['python'], '$VIVE_ROOT/surface/tools/context.py', '$RUN_ROOT/fixtures/' + identity + '/source.vive',
                       '--entry', selected, '--format', format, *options(entry)], 'context', history=history['id'],
                source_files=state_files, selected=selected, format=format, reordered=reordered)

    def public_api(label, identity, history, entry, only=False, reordered=False):
        command(label, [tools['python'], '$VIVE_ROOT/surface/vive', 'api', '$RUN_ROOT/fixtures/' + identity + '/source.vive',
                       '--entry', 'only_order' if only else 'run', *options(entry)], 'api', history=history['id'], only=only, reordered=reordered)

    def apply(label, identity, history, entry, expected, fragment, *, selected='run', target_file='source.vive', result='stale', after=None):
        command(label, [tools['python'], '$VIVE_ROOT/surface/vive', 'edit', 'apply', '$RUN_ROOT/fixtures/' + identity + '/' + target_file,
                       '--entry', selected, '--expect', expected, '--body-file', '$RUN_ROOT/requests/' + label + '.body', *options(entry)],
                'apply-' + result, code=0 if result == 'success' else 2, request=fragment, after=after,
                history=history['id'], selected=selected)

    command('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'lean-version', cwd='$VIVE_ROOT/core')
    command('rustc-version', [tools['rustc'], '-vV'], 'rustc-version')
    command('rustc-target-cfg', [tools['rustc'], '--print', 'cfg', '--target', tools['target']], 'rustc-cfg')
    for history in histories:
        identity = history['id']; entry, closure = fixture(identity, history)
        provider(identity + '-provider-before', entry, closure)
        original_files, edited_files = source_files(history, 'original'), source_files(history, 'edited')
        old_root = bound_revision(original_files, 'source.vive', entry, closure, basis)
        old_target = bound_revision(original_files, history['edit_file'], entry, closure, basis)
        for state in ('original', 'edited'):
            state_files = source_files(history, state)
            if state == 'edited':
                after = {identity + '/' + history['edit_file']: dict(kind='regular-file', mode='0640', text=state_files[history['edit_file']])}
                apply(identity + '-publish', identity, history, entry, old_target, history['edited_body'], selected=history['edit_entry'],
                      target_file=history['edit_file'], result='success', after=after)
                events[-1].update(next_revision=bound_revision(edited_files, history['edit_file'], entry, closure, basis),
                                  provider_revision=provider_revision(entry, closure, basis))
            prefix = identity + '-' + state
            command(prefix + '-check', [tools['python'], '$VIVE_ROOT/surface/vive', 'check', '$RUN_ROOT/fixtures/' + identity + '/source.vive', *options(entry)],
                    'check', history=identity)
            public_api(prefix + '-api', identity, history, entry)
            inspect(prefix + '-inspect', identity, history, state_files, entry, closure)
            if history['edit_file'] != 'source.vive':
                inspect(prefix + '-target-inspect', identity, history, state_files, entry, closure, history['edit_entry'], history['edit_file'])
            inspect(prefix + '-direct', identity, history, state_files, entry, closure, direct=True)
            for format in ('structured', 'source', 'auto'):
                context(prefix + '-context-' + format, identity, history, state_files, entry, format=format)
            if history['edit_file'] != 'source.vive':
                public_api(prefix + '-only-api', identity, history, entry, only=True)
                for format in ('structured', 'source', 'auto'):
                    context(prefix + '-only-' + format, identity, history, state_files, entry, selected='only_order', format=format)
            for style in ('inline', 'shared'):
                item = unit(history, state, style, behavior, providers)
                directory = '$RUN_ROOT/units/' + item['id']; generated = directory + '/generated.vive'
                facts = dict(unit=item, provider_entry=entry, closure=closure)
                command(item['id'] + '-emit', [tools['python'], '$VIVE_ROOT/surface/vive', 'emit-core-export', '$RUN_ROOT/fixtures/' + identity + '/source.vive',
                        '--entry', 'run', '--calls', style, '--export-name', 'surface_export', '--output', generated, '--map', directory + '/source-map.json', *options(entry)], 'emit', **facts)
                command(item['id'] + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', generated], 'core-admit', **facts)
                command(item['id'] + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', generated], 'unit-snapshot', **facts)
                command(item['id'] + '-reference', [tools['lake'], 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', generated,
                        directory + '/reference-inputs.json'], 'reference', cwd='$VIVE_ROOT/core', **facts)
                command(item['id'] + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', generated, 'surface_export'], 'rust-export', cwd='$VIVE_ROOT/core', **facts)
                for mode, flags in runtime.MODES.items():
                    binary = directory + '/' + mode + '.bin'
                    command(item['id'] + '-' + mode + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'], *flags,
                            '-Dwarnings', directory + '/observer.rs', '-o', binary], 'rust-build', mode=mode, **facts)
                    for index, row in enumerate(item['rows']):
                        command(item['id'] + '-' + mode + '-' + row['id'], [binary, str(index)], 'native', row=row, mode=mode, **facts)
        apply(identity + '-old-target', identity, history, entry, old_target, history['edited_body'], selected=history['edit_entry'], target_file=history['edit_file'])
        if history['edit_file'] != 'source.vive':
            apply(identity + '-old-root', identity, history, entry, old_root, '{ return host.keep(order, index); }')
        else:
            current = bound_revision(edited_files, 'source.vive', entry, closure, basis)
            for control in plan['invalid_edit_controls']:
                apply(control['id'], identity, history, entry, current, control['body'], result='invalid')
        provider(identity + '-provider-after', entry, closure, admit=False)
    history = histories[0]
    for control in ('private-provider-body-revision', 'equal-provider-entry-retarget', 'equal-import-target-retarget'):
        identity = control; entry, closure = fixture(identity, history)
        if control == 'equal-import-target-retarget':
            text = files[identity + '/core/provider.vive']['text']
            write(identity + '/core/first.vive', text); write(identity + '/core/second.vive', text)
            write(identity + '/core/route-provider.vive', 'import routed.vive\n')
            write(identity + '/core/routed.vive', target='first.vive')
            entry = '$RUN_ROOT/fixtures/' + identity + '/core/route-provider.vive'
            closure = [[entry, 'import routed.vive\n'], ['$RUN_ROOT/fixtures/' + identity + '/core/first.vive', text], *original_provider]
        initial = bound_revision(history['files'], 'source.vive', entry, closure, basis)
        for state in ('before', 'after'):
            if state == 'after':
                if control == 'private-provider-body-revision':
                    text = files[identity + '/core/provider.vive']['text'].replace('  set out 0', '  set out 1')
                    write(identity + '/core/provider.vive', text); closure = [[entry, text], *original_provider]
                elif control == 'equal-provider-entry-retarget':
                    text = files[identity + '/core/provider.vive']['text']; write(identity + '/core/provider-copy.vive', text)
                    entry = '$RUN_ROOT/fixtures/' + identity + '/core/provider-copy.vive'; closure = [[entry, text], *original_provider]
                else:
                    write(identity + '/core/routed.vive', target='second.vive'); closure[1][0] = '$RUN_ROOT/fixtures/' + identity + '/core/second.vive'
            prefix = identity + '-' + state
            provider(prefix, entry, closure)
            public_api(prefix + '-api', identity, history, entry)
            context(prefix + '-context', identity, history, history['files'], entry)
            inspect(prefix + '-inspect', identity, history, history['files'], entry, closure)
        apply(identity + '-stale', identity, history, entry, initial, history['edited_body'])
    identity = 'nested-public-field-order'
    for name, text in history['files'].items(): write(identity + '/' + name, text)
    types = frozen(HOST); provider_text = frozen(PROVIDER).replace('import ../../../core/bench/defradb-ordering/host.vive', 'import types.vive', 1)
    write(identity + '/schema/types.vive', types); write(identity + '/schema/provider.vive', provider_text)
    entry = '$RUN_ROOT/fixtures/' + identity + '/schema/provider.vive'
    for state in ('before', 'after'):
        if state == 'after':
            types = types.replace('host Condition fields:slice.str desc:bool', 'host Condition desc:bool fields:slice.str', 1)
            write(identity + '/schema/types.vive', types)
        closure = [[entry, provider_text], ['$RUN_ROOT/fixtures/' + identity + '/schema/types.vive', types]]
        prefix = identity + '-' + state
        provider(prefix, entry, closure, reordered=state == 'after')
        command(prefix + '-check', [tools['python'], '$VIVE_ROOT/surface/vive', 'check', '$RUN_ROOT/fixtures/' + identity + '/source.vive', *options(entry)], 'check', history=history['id'])
        public_api(prefix + '-api', identity, history, entry, reordered=state == 'after')
        context(prefix + '-context', identity, history, history['files'], entry, reordered=state == 'after')
    identity = 'provider-free'; fixture(identity, history)
    root = '$RUN_ROOT/fixtures/' + identity + '/source.vive'
    command('provider-free-inspect', [tools['python'], '$VIVE_ROOT/surface/vive', 'edit', 'inspect', root, '--entry', 'run'], 'provider-free-inspect')
    command('provider-free-apply', [tools['python'], '$VIVE_ROOT/surface/vive', 'edit', 'apply', root, '--entry', 'run', '--expect', source_revision(history['files']),
            '--body-file', '$RUN_ROOT/requests/provider-free-apply.body'], 'provider-free-refusal', code=2, request=history['edited_body'])
    command('provider-free-context', [tools['python'], '$VIVE_ROOT/surface/tools/context.py', root, '--entry', 'run', '--format', 'structured'], 'provider-free-refusal', code=2)
    actors = [event for event in events if event['action'] == 'command']
    require(len(actors) == 204 and len({a['label'] for a in actors}) == 204, 'changed authored tools actor count')
    return events


def check_context(answer, spec, history, source_plan, *, direct=False):
    files = spec['source_files']; selected = spec['selected']
    expected_api = api(history, source_plan, only=selected == 'only_order', reordered=spec.get('reordered', False))
    if not direct:
        same(answer['revision'], source_revision(files), 'wrong Source-only context revision')
        same(answer['profile'], 'scalar-0-readonly-host', 'wrong context profile')
        same(answer['validation'], 'surface-check-passed', 'unchecked host context')
    same(answer['module'], expected_api['module'], 'wrong context module')
    same(answer['entry'], selected, 'wrong context selection')
    full = deepcopy(source_plan['host_schema'] if len(files) > 1 else source_plan['host_schema'][:2])
    if spec.get('reordered'):
        full[1]['fields'].reverse()
    if answer.get('format') == 'source':
        require(not direct, 'direct description cannot return a source envelope')
        same(answer['files'], files, 'source context lost or changed logical Source files')
        same(answer['hosts'], full, 'full Source context lost provider host schema')
        return
    same(answer['hosts'], expected_api['hosts'], 'wrong selected host schema closure')
    same(answer['domains'], expected_api['domains'], 'wrong selected context domains')
    same(answer['sums'], expected_api.get('sums', {}), 'wrong selected context alternatives')
    same(answer['resources'], {}, 'host context invented resources')
    fn = answer['functions'][selected]
    wanted = expected_api['functions'][selected]
    same(fn['parameters'], [[name, kind, 'view'] for name, kind in wanted['parameters']], 'context lost exact host/view input')
    same(fn['result'], wanted['result'], 'context lost named result identity')
    same(fn['body'], body(history, files, selected), 'context returned wrong Source body')
    expected_calls = ([] if selected == 'only_order' or (history['edit_file'] == 'source.vive' and history['edited_body'] in files['source.vive'])
                      else ['first_desc7'] if history['edit_file'] == 'source.vive' else ['lib.ordering.keep'])
    same(fn['calls'], expected_calls, 'context returned wrong declared call dependencies')
    same(sorted(answer['functions']), sorted({selected, *expected_calls}), 'context function closure differs')
    for called in expected_calls:
        callee = answer['functions'][called]
        parameters = ([['order', {'host': 'Order'}, 'view']] if called == 'first_desc7' else
                      [['order', {'host': 'Order'}, 'view'], ['index', {'host': 'Index'}, 'view']])
        same(callee['parameters'], parameters, 'context lost callee host/view signature')
        same(callee['result'], 'Reply' if called == 'first_desc7' else 'lib.ordering.Reply', 'context lost callee named result')
        same(callee['body'], 'Core binding' if called == 'first_desc7' else 'omitted; use --expand lib.ordering.keep', 'context confused omitted/provider bodies')
    same(answer['boundaries']['core_admission'], 'not-run', 'context overstates Core execution')
    same(answer['boundaries']['signatures'], 'not behavior summaries', 'context overstates behavior knowledge')


def check_inspect(answer, spec, history, basis, source_plan):
    revision = bound_revision(spec['source_files'], spec['target_file'], spec['provider_entry'], spec['closure'], basis)
    same(answer['entry'], spec['selected'], 'wrong inspected function')
    same(answer['revision'], revision, 'wrong combined edit revision')
    same(answer['provider_revision'], provider_revision(spec['provider_entry'], spec['closure'], basis), 'wrong provider closure revision')
    same(answer['body'], body(history, spec['source_files'], spec['selected']), 'wrong inspected body')
    same(answer['profile'], 'scalar-0-readonly-host', 'wrong provider-aware inspection profile')
    same(answer['validation'], 'surface-check-passed', 'provider-aware inspection failed Source checking')
    same(answer['revision_scope'], 'surface-source-graph-and-core-provider-closure', 'wrong edit revision scope')
    same(answer['core_admission'], 'not-run', 'inspection overstates execution')
    same(answer['experiment'], 'provider-bound-edit-v1', 'wrong provider-aware inspection protocol')
    if spec['kind'] == 'direct-inspect':
        same(answer['context_status'], 'checked-signatures', 'direct inspection omitted checked context')
        check_context(answer['context'], spec, history, source_plan, direct=True)
        same(answer['context']['boundaries']['revision'],
             'enclosing combined source revision; compiler, foreign implementations, tests and intent unbound',
             'direct context confused Source and combined revisions')


def check_snapshot(answer, spec, source_plan, artifact=None):
    require(type(answer['version']) is int and answer['version'] == 1, 'unsupported checked snapshot')
    expected_sources = spec['closure']
    entry = spec['provider_entry']
    selected_plan = deepcopy(source_plan)
    if spec.get('reordered'):
        selected_plan['host_schema'][1]['fields'].reverse()
    if artifact is not None:
        entry = '$RUN_ROOT/units/' + spec['unit']['id'] + '/generated.vive'
        expected_sources = [[entry, artifact['core']], *expected_sources]
        runtime.check_declaration(answer['interface'], spec['unit'], selected_plan)
    else:
        runtime.check_schema(answer['interface'], selected_plan)
    same(answer['entry'], entry, 'wrong checked Core entry')
    same(answer['sources'], expected_sources, 'wrong ordered Core source closure/bytes')


def git_obligations(data, count):
    revision, build = data['source_revision'], data['core_tools_built_from']
    head = (['rev-parse', 'HEAD'], revision + '\n')
    status = (['status', '--porcelain', '--', *DEPENDENCIES], '')
    result = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
              (['diff', build, revision, '--', 'core'], ''), (['check-ignore', data['artifacts_relative']], data['artifacts_relative'] + '\n'),
              (['rev-parse', '--show-object-format'], 'sha1\n')]
    result.extend((['rev-parse', revision + ':' + path], data['source_objects'][path] + '\n') for path in DEPENDENCIES)
    result.extend((['show', freeze + ':' + path], frozen(path)) for path, freeze in FREEZES.items())
    for _ in range(count): result += [head, status, head, status]
    return [*result, head, status]


def validate_report(data, plan, source_plan, behavior, providers):
    """Strict finite tools receipt; synthetic or forged transcripts are unauthenticated."""
    try:
        return _validate_report(data, plan, source_plan, behavior, providers)
    except (KeyError, TypeError, IndexError, RuntimeError) as error:
        raise ValueError('malformed host tools receipt: ' + str(error)) from error


def _validate_report(data, plan, source_plan, behavior, providers):
    same(data['status'], PASSED, 'not a passing complete host tools receipt')
    for supplied, path in ((plan, PLAN), (source_plan, SOURCE), (behavior, 'surface/tests/host-ordering/behavior.json'),
                           (providers, 'surface/tests/host-ordering/provider-cases.json')):
        same(supplied, decode(frozen(path)), 'changed frozen tools input')
    same(data['contracts'], dict(plan=plan, source_plan=source_plan, behavior=behavior, providers=providers), 'changed retained tools contracts')
    same(data['freezes'], [{'path': path, 'revision': revision} for path, revision in FREEZES.items()], 'wrong tools freezes')
    same(data['coverage'], COUNTS, 'tools counters differ')
    same(data['fixture_corrections'], decode(frozen(CORRECTIONS)), 'unreviewed fixture correction')
    require(data['artifacts_verified'] is True, 'retained generated input verification did not finish')
    same(data['environment'], dict(VIVE_LOOP_PROFILE=None, child_RUSTUP_AUTO_INSTALL='0'), 'changed tools environment policy')
    require(data['source_execution'] is True and data['reference_execution'] is True and data['native_execution'] is True,
            'missing actual tools runtime scope')
    relative = data['artifacts_relative']
    require(type(relative) is str and not PurePosixPath(relative).is_absolute() and PurePosixPath(relative).as_posix() == relative and
            len(PurePosixPath(relative).parts) > 1 and PurePosixPath(relative).parts[0] == '.local' and
            '..' not in PurePosixPath(relative).parts, 'invalid ignored run path')
    basis = path_basis(data['revision_path_basis'], relative)
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(data[key]) is str and re.fullmatch('[0-9a-f]{40}', data[key]) is not None, 'non-immutable tools pin')
        same(runtime.git_read('rev-parse', '--verify', data[key] + '^{commit}').strip(), data[key], 'unknown tools source/build pin')
    same(runtime.git_read('diff', data['core_tools_built_from'], data['source_revision'], '--', 'core'), '', 'Core differs from actual tools build')
    same(sorted(data['source_objects']), sorted(DEPENDENCIES), 'wrong tools dependency set')
    for path in DEPENDENCIES:
        same(runtime.git_read('rev-parse', data['source_revision'] + ':' + path).strip(), data['source_objects'][path], 'changed tools dependency identity')
    tools = data['tools']
    require(set(tools) == {'python', 'lake', 'rustc', 'target'} and all(type(v) is str and bool(v) for v in tools.values()), 'missing tools identity')
    require(re.fullmatch('[A-Za-z0-9_.-]+', tools['target']) is not None, 'invalid actual Rust target')
    events = actor_program(plan, source_plan, behavior, providers, tools, basis, native=data.get("native_backend") == "c")
    actors = [event for event in events if event['action'] == 'command']
    records = unique(data['commands'], lambda row: row['label'], 'tools actor')
    same(list(records), [event['label'] for event in actors], 'missing/extra/misordered tools actor')
    artifacts = unique(data['artifacts'], lambda row: row['id'], 'tools runtime artifact')
    wanted_artifacts = [event['unit']['id'] for event in actors if event['kind'] == 'emit']
    same(list(artifacts), wanted_artifacts, 'missing/extra tools runtime units')
    base = data['base_protection']
    same(sorted(base), [HOST, PROVIDER], 'wrong immutable provider protection closure')
    for path, rows in base.items():
        require(type(rows) is list and len(rows) == 1, 'bad immutable provider protection')
        row = rows[0]
        same({k: row[k] for k in ('path', 'resolved', 'kind', 'hex')},
             dict(path='.', resolved='$VIVE_ROOT/' + path, kind='regular-file', hex=frozen(path).encode().hex()), 'protected provider differs from frozen bytes')
        require(type(row.get('mode')) is str and re.fullmatch('[0-7]{4}', row['mode']) is not None, 'missing provider mode')
    histories = {history['id']: history for history in plan['histories']}
    for spec in actors:
        record = records[spec['label']]
        require(type(record.get('returncode')) is int and record['returncode'] == spec['code'] and 'outcome' not in record, 'failed or interrupted tools actor')
        require(type(record.get('stdout')) is str and type(record.get('stderr')) is str, 'lost tools actor streams')
        same(record['argv'], spec['argv'], 'wrong tools actor argv')
        same(record['cwd'], spec['cwd'], 'wrong tools actor cwd')
        require(not record['stderr'] if spec['code'] == 0 else not record['stdout'], 'wrong tools actor output stream')
        for phase in ('before', 'after'):
            same(record['protected_' + phase], dict(fixtures=tree(spec[phase], basis), base=base), 'source/provider bytes/modes/kinds/links/residue differ')
        same(record['request'], spec['request'], 'wrong retained input-only request/body')
        text = record['stdout'] if spec['code'] == 0 else record['stderr']
        kind = spec['kind']
        history = histories.get(spec.get('history'))
        if kind == 'lean-version': require(text.startswith('Lean (version '), 'missing Lean version')
        elif kind == 'rustc-version': require('host: ' + tools['target'] in text.splitlines(), 'wrong actual Rust target')
        elif kind == 'rustc-cfg': require('target_pointer_width="64"' in text.splitlines(), 'tools native lane is not 64-bit')
        elif kind == 'core-admit': require(text.startswith('checked '), 'missing actual Core admission')
        elif kind == 'snapshot': check_snapshot(decode(text), spec, source_plan)
        elif kind == 'check':
            same(decode(text), dict(status='checked', profile='scalar-0-readonly-host', functions=2 if history['edit_file'] == 'source.vive' else 4,
                                    core_admission='not-run'), 'wrong Source check contract')
        elif kind == 'api': same(decode(text), api(history, source_plan, only=spec['only'], reordered=spec['reordered']), 'wrong exact Source API/fingerprint')
        elif kind in ('inspect', 'direct-inspect'): check_inspect(decode(text), spec, history, basis, source_plan)
        elif kind == 'context':
            answer = decode(text); check_context(answer, spec, history, source_plan)
            if spec['format'] == 'source': same(answer.get('format'), 'source', 'source format was not honored')
            if spec['format'] == 'structured': require(answer.get('format') != 'source', 'structured format was not honored')
            if spec['format'] == 'auto':
                stem = spec['label'].removesuffix('auto')
                structured = decode(records[stem + 'structured']['stdout']); source = decode(records[stem + 'source']['stdout'])
                size = lambda value: len(json.dumps(value, separators=(',', ':'), ensure_ascii=False).encode())
                same(answer, source if size(source) < size(structured) else structured, 'auto did not select the documented complete envelope')
        elif kind == 'apply-success':
            answer = decode(text)
            same({k: answer[k] for k in ('status', 'revision', 'validation', 'profile', 'provider_revision')},
                 dict(status='applied', revision=spec['next_revision'], validation='surface-check-passed', profile='scalar-0-readonly-host',
                      provider_revision=spec['provider_revision']), 'wrong successful edit/revision')
            require(answer['durability'] in ('fsync-completed', 'unconfirmed'), 'missing publication durability status')
        elif kind in ('apply-stale', 'apply-invalid', 'provider-free-refusal'):
            answer = decode(text); same(answer['status'], 'rejected', 'wrong edit/context refusal status')
            if kind == 'apply-stale': same(answer['code'], 'E_STALE', 'wrong stale refusal')
            else: same(answer['diagnostic']['code'], 'S_VIEW' if kind == 'apply-invalid' else 'S_LIBRARY', 'wrong invalid/provider-free refusal')
        elif kind == 'provider-free-inspect':
            answer = decode(text); same(answer['validation'], 'surface-check-failed', 'provider-free inspect claimed admission')
            same(answer['diagnostic']['code'], 'S_LIBRARY', 'wrong provider-free inspection diagnostic')
            same(answer['revision'], source_revision(histories['direct-error-body-edit']['files']), 'wrong provider-free Source revision')
            same(answer['body'], histories['direct-error-body-edit']['original_body'], 'wrong provider-free inspected body')
            same(answer['core_admission'], 'not-run', 'provider-free inspection overstates Core admission')
        else:
            item = spec['unit']; artifact = artifacts[item['id']]
            directory = '$RUN_ROOT/units/' + item['id']
            if kind == 'emit':
                same(text, '', 'file emission used stdout')
                require(type(artifact['core']) is str and bool(artifact['core'].strip()), 'missing generated Core')
                require(artifact['map']['source'] == 'source.vive' and type(artifact['map']['mappings']) is list and bool(artifact['map']['mappings']), 'missing Source map')
            elif kind == 'unit-snapshot':
                same(decode(text), artifact['snapshot'], 'raw generated Core snapshot differs')
                check_snapshot(artifact['snapshot'], spec, source_plan, artifact)
            elif kind == 'reference':
                same(artifact['inputs'], runtime.reference_inputs(item), 'wrong Reference input tape')
                same(decode(text), reference_expected(item), 'wrong literal original/edited Reference behavior')
                same(artifact['reference'], decode(text), 'raw Reference artifact differs')
            elif kind == 'rust-export':
                require(bool(text.strip()), 'empty Rust export'); same(artifact['rust'], text, 'raw/generated Rust differs')
                same(artifact['observer'], runtime.render_observer(item), 'trusted Rust observer changed')
            elif kind == 'rust-build': same(text, '', 'Rust build used unexpected stdout')
            elif kind == 'native': same(decode(text), native_expected(spec['row']), 'wrong literal original/edited native behavior/allocation/input observation')
            else: raise ValueError('unknown tools actor kind')
    for history in histories.values():
        prefix = history['id'] + '-provider-'
        same(decode(records[prefix + 'before-snapshot']['stdout']), decode(records[prefix + 'after-snapshot']['stdout']), 'provider changed across successful Source body edit')
        for state in ('original', 'edited'):
            prefix = history['id'] + '-' + state
            public = decode(records[prefix + '-inspect']['stdout']); direct = decode(records[prefix + '-direct']['stdout'])
            same({key: value for key, value in direct.items() if key not in ('context', 'context_status')}, public,
                 'direct/public provider-aware inspection metadata differ')
    for identity in ('private-provider-body-revision', 'equal-provider-entry-retarget', 'equal-import-target-retarget'):
        a = decode(records[identity + '-before-snapshot']['stdout']); b = decode(records[identity + '-after-snapshot']['stdout'])
        same(a['interface'], b['interface'], 'same-interface stale control changed public metadata')
        require(a['sources'] != b['sources'] or a['entry'] != b['entry'], 'retarget/body control did not alter actual provider identity')
    obligations = git_obligations(data, len(actors))
    require(len(data['git_commands']) == len(obligations), 'missing tools source guards')
    for i, (record, (argv, stdout)) in enumerate(zip(data['git_commands'], obligations)):
        same(record['label'], 'git-' + str(i), 'wrong source guard order')
        require(type(record.get('returncode')) is int and record['returncode'] == 0 and 'outcome' not in record, 'failed tools Git guard')
        same(record['argv'], ['git', *argv], 'wrong source guard argv'); same(record['cwd'], '$VIVE_ROOT', 'wrong Git cwd')
        same(record['stdout'], stdout, 'wrong source guard output'); same(record['stderr'], '', 'lost Git stderr')
    binaries = [spec['argv'][-1] for spec in actors if spec['kind'] == 'rust-build']
    same([row['path'] for row in data['cleanup']], binaries, 'wrong owned Rust cleanup coverage')
    for row in data['cleanup']:
        require(row['removed'] is True and row['active_consumers'] == [] and type(row['recovered_allocated_bytes']) is int and
                row['recovered_allocated_bytes'] >= 0, 'owned executable was not safely retired')
    same(data['recovered_allocated_bytes'], sum(row['recovered_allocated_bytes'] for row in data['cleanup']), 'wrong cleanup byte accounting')
    return dict(commands=204, units=8, Reference=24, builds=16, native=48, stale=6, invalid=2, schema=1, provider_free=3)
