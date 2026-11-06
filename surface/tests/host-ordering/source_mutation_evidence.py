"""Frozen host mutation roles, exact edits and retained-receipt validation.

No compiler or semantic oracle runs here. Immutable Git reads bind the reviewed
source exception; successful transcripts are not cryptographic authentication.
"""
from copy import deepcopy
from functools import lru_cache
from importlib import import_module
import os
from pathlib import Path
import posixpath
import re

runtime = import_module('surface.tests.host-ordering.run_source_runtime')
ROOT, CORE, HERE = runtime.ROOT, runtime.CORE, runtime.HERE
require, same, decode, unique = runtime.require, runtime.same, runtime.decode, runtime.unique
PLAN_PATH = 'surface/tests/host-ordering/mutations-plan.json'
REVIEW_PATH = 'surface/tests/host-ordering/mutations-dependency-review.json'
OWN_PATHS = ('surface/tests/host-ordering/run_source_mutations.py',
             'surface/tests/host-ordering/source_mutation_evidence.py',
             'surface/tests/component/test_host_mutation_receiver.py')
FREEZES = {**runtime.FREEZES,
           PLAN_PATH: '211114b2ecdbf3409378c88c13ed70607cc8877b',
           REVIEW_PATH: '19d4304d10bac5a06d29acefe606753ea07c788c'}
PASSED = 'passed-bounded-Source-host-mutation-controls'
COUNTS = dict(source_programs=7, source_checks=7, source_apis=7,
              original_core_admissions=14, provider_admissions=2, provider_snapshots=4,
              admitted_abi_controls=4, admitted_semantic_mutants=10,
              total_core_admissions=28, nominal_refusals=2,
              original_rust_exports=10, mutant_rust_exports=10, rust_builds=10,
              reference_observations=14, native_observations=14,
              changed_witnesses_per_backend=10, unchanged_siblings_per_backend=4,
              commands=149)
ENVIRONMENT = dict(VIVE_LOOP_PROFILE=None, historical_VIVE_LOOP_PROFILE='unrecorded',
                   child_RUSTUP_AUTO_INSTALL='0')


from surface.tests.cross_layer.native_commands import interface_command

def git_read(*argv):
    return runtime.git_read(*argv)


@lru_cache(maxsize=7)
def frozen_text(path):
    require(path in FREEZES, 'unreviewed mutation contract')
    return git_read('show', FREEZES[path] + ':' + path)


def load_contracts():
    return {key: decode(frozen_text(path)) for key, path in (
        ('plan', PLAN_PATH), ('review', REVIEW_PATH),
        ('source_plan', 'surface/tests/host-ordering/source-plan.json'),
        ('behavior', 'surface/tests/host-ordering/behavior.json'),
        ('providers', 'surface/tests/host-ordering/provider-cases.json'))}


def dependencies(contracts):
    review = contracts['review']
    return tuple(dict.fromkeys(['core', *[r['path'] for r in review['equal_executed_dependencies']],
                              *OWN_PATHS, PLAN_PATH, REVIEW_PATH]))


def initializer_state(contracts):
    return [{'path': row['path'], 'present': os.path.lexists(ROOT / row['path'])}
            for row in contracts['review']['package_initializers']]


def build_units(contracts):
    plan = contracts['plan']
    all_units = runtime.build_units(contracts['source_plan'], contracts['behavior'], contracts['providers'])
    by_id = {u['id']: u for u in all_units}
    units = []
    for name, source in plan['sources'].items():
        for style in plan['parameters']['call_styles']:
            unit = deepcopy(by_id[name + '/' + style])
            same(unit['files'], source['files'], 'mutation Source differs from frozen functional input')
            same(unit['input_records'], source['shape']['incoming_roots'], 'changed authored mutation roots')
            same(unit['outputs'], len(source['shape']['outputs']), 'changed authored output width')
            units.append(unit)
    same(len(units), 14, 'wrong original mutation unit count')
    return units


def build_mutants(contracts):
    result = []
    for category, key in (('abi', 'ABI_drift_controls'), ('semantic', 'semantic_mutants'),
                          ('nominal', 'nominal_refusal_controls')):
        for control in contracts['plan'][key]:
            for style in control['styles']:
                result.append(dict(id=control['id'] + '/' + style, category=category,
                    unit=control['source_case'] + '/' + style, control=deepcopy(control)))
    same([sum(m['category'] == c for m in result) for c in ('abi', 'semantic', 'nominal')], [4, 10, 2],
         'wrong mutation categories')
    return result


def selected_rows(contracts, spec, unit):
    """Input selection and changed answers come solely from frozen literals."""
    originals = {r['id']: r for r in unit['rows']}
    rows = []
    for observation in spec['control']['observations']:
        original = originals[observation['id']]
        same(runtime.project_source(original, unit), observation['original'], 'changed original literal')
        changed = observation['changed']
        require(type(changed['ok']) is bool and type(changed['words']) is list and
                all(type(x) is int and 0 <= x < 2**64 for x in changed['words']), 'invalid changed word literal')
        role = observation['role']
        require(role in ('changed-witness', 'unchanged-success-sibling'), 'unknown mutation observation role')
        require((changed != observation['original']) == (role == 'changed-witness'), 'nondiscriminating mutation role')
        rows.append(dict(id=original['id'], **{k: deepcopy(original[k]) for k in ('order', 'index') if k in original},
                         answer=deepcopy(changed), original=deepcopy(observation['original']), role=role))
    return rows


def reference_inputs(rows):
    return [dict(id=r['id'], procedure=runtime.SYMBOL, inputs=[runtime.transport.host_order(r['order']),
            *([runtime.transport.host_index(r['index'])] if 'index' in r else [])]) for r in rows]


def expected_reference(rows):
    return [dict(id=r['id'], **r['answer'], fault=None, allocations=0, owners_created=0,
                 owners_released=[], elements_held=0, byte_regions=runtime.transport.text_regions(t['inputs']))
            for r, t in zip(rows, reference_inputs(rows))]


def expected_native(row):
    return dict(**row['answer'], allocations=dict(alloc=0, alloc_zeroed=0, realloc=0, dealloc=0), unchanged_input=True)


def observer(unit, rows):
    selected = dict(unit, rows=rows)
    return runtime.render_observer(selected)


def root_procedure(interface):
    procedures = unique(interface['procedures'], lambda p: p['name'], 'checked procedure')
    require(runtime.SYMBOL in procedures, 'missing checked export')
    return procedures[runtime.SYMBOL]


def imports(text, source, artifacts_relative):
    """Resolve reviewed imports lexically; actual loader snapshots bind targets."""
    physical = source.replace('$RUN_ROOT', '/vive/' + artifacts_relative).replace('$VIVE_ROOT', '/vive')
    result = []
    for index, line in enumerate(text.splitlines()):
        if not line.startswith('import '):
            continue
        target = line.removeprefix('import ')
        require(target and not any(c.isspace() for c in target), 'ambiguous generated import')
        resolved = posixpath.normpath(posixpath.join(posixpath.dirname(physical), target.replace('$VIVE_ROOT', '/vive')))
        require(resolved.startswith('/vive/'), 'generated import escaped reviewed repository')
        result.append(dict(line=index + 1, text=line, target='$VIVE_ROOT/' + resolved[len('/vive/'):]))
    require(len(result) == 1, 'expected exactly one generated provider import')
    return result


def mutate(text, interface, spec, unit):
    """Make one exact, procedure/continuation-scoped edit; never run a mutant."""
    lines = text.splitlines(keepends=True)
    starts = [i for i, line in enumerate(lines) if re.match(r'(?:private )?proc surface_export\b', line)]
    require(len(starts) == 1, 'missing or duplicate export anchor')
    begin = starts[0]
    ends = [i for i in range(begin + 1, len(lines)) if lines[i].strip() == 'end']
    require(bool(ends), 'unterminated export')
    end = ends[0]
    require(not any(re.match(r'(?:private )?proc\b', lines[i]) for i in range(begin + 1, end)), 'nested procedure anchor')
    procedure = root_procedure(interface)
    formals = procedure['formals']
    names = [f['name'] for f in formals]
    header = re.fullmatch(r'proc surface_export in (.+?) ok (.+?) err(.*?)\n', lines[begin])
    require(header is not None, 'unsupported checked export header')
    declarations = re.findall(r'(?:val )?\w+\??:[\w.]+', header[1])
    require(' '.join(declarations) == header[1], 'ambiguous formal declarations')
    same([d.split(':')[0].removeprefix('val ').removesuffix('?') for d in declarations], names, 'header/checked formal roles differ')
    control = spec['control']['id']
    roles = dict(inputs=names[:len(unit['input_records'])], outputs=names[len(unit['input_records']):])
    continuation = None
    if control == 'unused-root-nominal-drift':
        require(declarations[0] == 'val ' + names[0] + ':Order', 'wrong unused-root anchor')
        changed = declarations.copy(); changed[0] = 'val ' + names[0] + ':Index'
        index = begin; replacement = lines[index].replace(header[1], ' '.join(changed), 1)
    elif control == 'exchange-entry-root-positions':
        same(declarations[:2], ['val ' + names[0] + ':Order', 'val ' + names[1] + ':Index'], 'wrong positional roots')
        changed = declarations.copy(); changed[:2] = reversed(changed[:2])
        index = begin; replacement = lines[index].replace(header[1], ' '.join(changed), 1)
    else:
        provider = spec['control'].get('provider_call', 'ordering_host')
        calls = [i for i in range(begin + 1, end) if re.match(r'  call ' + re.escape(provider) + r'\s', lines[i])]
        require(len(calls) == 1, 'missing or ambiguous selected provider call')
        call = calls[0]; tokens = lines[call].split()
        providers = unique(interface['procedures'], lambda p: p['name'], 'provider declaration')
        require(provider in providers, 'missing checked provider signature')
        provider_formals = providers[provider]['formals']
        require(len(tokens) == len(provider_formals) + 5 and tokens[-3] == '->', 'wrong call arity/continuations')
        actuals = tokens[2:-3]
        roles.update(provider=provider, actuals=dict(zip([f['name'] for f in provider_formals], actuals)),
                     success=tokens[-2], error=tokens[-1])
        if control == 'swap-differently-typed-call-operands':
            same(actuals[:2], names[:2], 'wrong nominal call input roles')
            changed = tokens.copy(); changed[2:4] = reversed(changed[2:4])
            index = call; replacement = '  ' + ' '.join(changed) + '\n'
        else:
            outputs = [i for i, f in enumerate(provider_formals) if f['ty'] == {'kind': 'word'} and
                       f['entry'] is False and f['ok'] is True and f['err'] is True]
            require(len(outputs) == 1, 'ambiguous provider payload role')
            word = actuals[outputs[0]]
            continuation = tokens[-2] if spec['control']['edge'] == 'success' else tokens[-1]
            labels = [i for i in range(begin + 1, end) if lines[i].strip() == continuation + ':']
            require(len(labels) == 1, 'missing or duplicate selected continuation')
            label = labels[0]
            following = next((i for i in range(label + 1, end) if re.fullmatch(r'\w+:\n', lines[i])), end)
            block = [line.strip().split() for line in lines[label + 1:following]]
            require(len(block) == 4 and len(block[0]) == 3 and block[0][0] == 'set' and block[0][2] == word,
                    'selected capture is not unique/direct')
            payload = block[0][1]
            tag = block[1][1] if len(block[1]) == 3 else None
            expected_tag = '1' if spec['control']['edge'] == 'success' else '0'
            require(block[1] == ['set', tag, expected_tag] and len(block[2]) == 5 and
                    block[2][:4] == ['le', payload, '255', 'else'] and len(block[3]) == 2 and block[3][0] == 'jump',
                    'changed capture/tag/guard/continuation pattern')
            if unit['outputs'] == 2:
                same([tag, payload], names[-2:], 'captured word is not the public payload')
            else:
                locals_ = ' '.join(line.strip().removeprefix('locals ') for line in lines[begin + 1:end] if line.startswith('  locals '))
                require(tag != payload and all(name not in names and locals_.split().count(name + ':word') == 1
                                               for name in (tag, payload)), 'ignored payload/tag must be distinct local words')
            roles.update(provider_word=word, tag=tag, payload=payload, failure=block[2][4])
            if control == 'lose-selected-error-seven':
                index = label + 1; replacement = '  set ' + payload + ' 0\n'
            elif control == 'confuse-error-zero-with-success-zero':
                index = label + 2; replacement = '  set ' + tag + ' 1\n'
            else:
                require(control in ('skip-selected-error-domain-guard', 'skip-ignored-success-domain-guard',
                                    'skip-ignored-error-domain-guard'), 'unknown semantic mutation')
                index = label + 3; replacement = '  le ' + payload + ' 4294967295 else ' + block[2][4] + '\n'
    original = lines[index]
    require(original != replacement, 'mutation made no edit')
    changed_lines = lines.copy(); changed_lines[index] = replacement
    changed = ''.join(changed_lines)
    same(sum(a != b for a, b in zip(lines, changed_lines)), 1, 'mutation changed multiple lines')
    return changed, dict(procedure=runtime.SYMBOL, continuation=continuation, line=index + 1,
                         original=original, replacement=replacement, roles=roles)


def changed_interface(interface, spec):
    expected = deepcopy(interface)
    formals = root_procedure(expected)['formals']
    identity = spec['control']['id']
    if identity == 'unused-root-nominal-drift':
        formals[0]['ty'] = {'kind': 'host-record', 'name': 'Index'}
    elif identity == 'exchange-entry-root-positions':
        formals[:2] = reversed(formals[:2])
    return expected


def review_obligations(data, contracts):
    review = contracts['review']; old, new = review['functional_source'], review['reviewed_source']
    result = [(['rev-parse', old + ':core'], review['functional_core_tree'] + '\n'),
              (['rev-parse', review['functional_actual_core_build'] + ':core'], review['functional_build_core_tree'] + '\n'),
              (['rev-parse', new + ':core'], review['required_mutation_core_tree'] + '\n'),
              (['rev-parse', data['source_revision'] + ':core'], review['required_mutation_core_tree'] + '\n'),
              (['diff', '--name-only', old, new, '--', 'core'], ''.join(r['path'] + '\n' for r in review['core_document_deltas']))]
    for row in review['core_document_deltas']:
        result += [(['rev-parse', revision + ':' + row['path']], row[key] + '\n')
                   for revision, key in ((old, 'before'), (new, 'after'))]
    for row in review['equal_executed_dependencies']:
        result += [(['rev-parse', revision + ':' + row['path']], row['object'] + '\n')
                   for revision in (old, new, data['source_revision'])]
    for row in review['package_initializers']:
        require(row['present'] is False and row['object'] is None, 'unreviewed initializer policy')
        result += [(['ls-tree', revision, '--', row['path']], '') for revision in (old, new, data['source_revision'])]
    return result


def git_obligations(data, contracts):
    revision, build = data['source_revision'], data['core_tools_built_from']
    relative = data['artifacts_relative']
    require(type(relative) is str and Path(relative).as_posix() == relative and not Path(relative).is_absolute() and
            len(Path(relative).parts) > 1 and Path(relative).parts[0] == '.local' and '..' not in Path(relative).parts,
            'invalid isolated artifact path')
    head = (['rev-parse', 'HEAD'], revision + '\n')
    status = (['status', '--porcelain', '--', *dependencies(contracts),
               *[r['path'] for r in contracts['review']['package_initializers']]], '')
    result = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
              (['diff', build, revision, '--', 'core'], ''), (['check-ignore', relative], relative + '\n')]
    result += [(['rev-parse', revision + ':' + path], data['source_objects'][path] + '\n') for path in dependencies(contracts)]
    result += [(['show', freeze + ':' + path], frozen_text(path)) for path, freeze in FREEZES.items()]
    result += review_obligations(data, contracts)
    # Before/after every original unit and mutant, plus the final provider capture.
    for _ in range(30):
        result += [head, status, head, status]
    return [*result, head, status]


def validate_functional(data, contracts):
    review = contracts['review']
    same(data['source_revision'], review['functional_source'], 'wrong functional source revision')
    same(data['core_tools_built_from'], review['functional_actual_core_build'], 'wrong functional build revision')
    return runtime.validate_report(data, contracts['source_plan'], contracts['behavior'], contracts['providers'])


def _command(row, argv, code=0, cwd='$VIVE_ROOT'):
    require(type(row) is dict and type(row.get('returncode')) is int and row['returncode'] == code and
            'outcome' not in row, 'failed/interrupted actor cannot qualify')
    require(type(row.get('argv')) is list and all(type(x) is str for x in row['argv']), 'malformed actor argv')
    same(row['argv'], argv, 'wrong actor argv'); same(row['cwd'], cwd, 'wrong actor cwd')
    require(type(row.get('stdout')) is str and type(row.get('stderr')) is str, 'lost actor streams')
    require(not row['stderr'] if code == 0 else not row['stdout'], 'wrong actor stream')
    return row['stdout'] if code == 0 else row['stderr']


def validate_report(data):
    try:
        return _validate_report(data)
    except (KeyError, TypeError, IndexError, RuntimeError, AttributeError) as error:
        raise ValueError('malformed host mutation receipt: ' + str(error)) from error


def _validate_report(data):
    contracts = load_contracts(); same(data['contracts'], contracts, 'changed frozen mutation contracts')
    same(data['status'], PASSED, 'not a complete mutation receipt')
    same(data['coverage'], COUNTS, 'mutation coverage differs')
    require(data['artifacts_verified'] is True, 'retained artifact verification did not finish')
    same(data['environment'], ENVIRONMENT, 'changed environment boundary')
    same(data['initializers_before'], [dict(path=r['path'], present=False) for r in contracts['review']['package_initializers']], 'initializer was present')
    same(data['initializers_after'], data['initializers_before'], 'initializer appeared')
    same(data['functional_validation'], validate_functional(data['functional'], contracts), 'functional prerequisite validation differs')
    same(data['freezes'], [dict(path=p, revision=r) for p, r in FREEZES.items()], 'wrong frozen pins')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(data[key]) is str and re.fullmatch('[0-9a-f]{40}', data[key]) is not None, 'non-immutable revision')
        same(git_read('rev-parse', '--verify', data[key] + '^{commit}').strip(), data[key], 'unknown revision')
    same(git_read('diff', data['core_tools_built_from'], data['source_revision'], '--', 'core'), '', 'actual Core build differs')
    same(sorted(data['source_objects']), sorted(dependencies(contracts)), 'wrong dependency set')
    for path in dependencies(contracts):
        same(git_read('rev-parse', data['source_revision'] + ':' + path).strip(), data['source_objects'][path], 'wrong source object')
    for argv, stdout in review_obligations(data, contracts):
        same(git_read(*argv), stdout, 'reviewed prerequisite exception no longer applies')
    units = build_units(contracts); specs = build_mutants(contracts); unit_map = {u['id']: u for u in units}
    commands = unique(data['commands'], lambda r: r['label'], 'actor')
    originals = unique(data['originals'], lambda r: r['id'], 'original')
    mutants = unique(data['mutants'], lambda r: r['id'], 'mutant')
    cases = unique(data['cases'], lambda r: r['id'], 'Source case')
    providers = unique(data['providers'], lambda r: r['id'], 'provider')
    observations = unique(data['observations'], lambda r: (r['mutant'], r['id']), 'native observation')
    same(list(originals), [u['id'] for u in units], 'original unit coverage/order differs')
    same(list(mutants), [m['id'] for m in specs], 'mutant coverage/order differs')
    same(list(cases), list(contracts['plan']['sources']), 'Source case coverage/order differs')
    same(list(providers), ['ordering', 'controls'], 'provider coverage/order differs')
    tools = data['tools']
    require(all(type(tools[k]) is str and tools[k] for k in ('python', 'lake', 'rustc', 'target')), 'missing tool identity')
    wanted = []

    def command(label, argv, code=0, cwd='$VIVE_ROOT'):
        argv = interface_command(argv, native=data.get('native_backend') == 'c')
        wanted.append(label); require(label in commands, 'missing actor: ' + label)
        return _command(commands[label], argv, code, cwd)

    old_commands = {c['label']: c for c in data['functional']['commands']}
    same(command('lean-version', [tools['lake'], 'env', 'lean', '--version'], cwd='$VIVE_ROOT/core'),
         old_commands['lean-version']['stdout'], 'Lean identity changed')
    same(command('rustc-version', [tools['rustc'], '-vV']), data['functional']['tools']['rustc_verbose'], 'Rust identity changed')
    same(tools['target'], data['functional']['tools']['target'], 'Rust target changed')
    same(command('rustc-target-cfg', [tools['rustc'], '--print', 'cfg', '--target', tools['target']]).splitlines(),
         data['functional']['tools']['rustc_cfg'], 'Rust target configuration changed')
    source_plan = contracts['source_plan']
    for identity in providers:
        source = '$VIVE_ROOT/' + source_plan['providers'][identity]['source']
        require(command(identity + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source]).startswith('checked '), 'provider refused')
        snapshot = decode(command(identity + '-snapshot-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source]))
        same(providers[identity]['before'], snapshot, 'provider snapshot summary differs')
        runtime.check_snapshot(snapshot, source, runtime.provider_sources(identity, source_plan), None, source_plan)
    old_subjects = {s['id']: s for s in data['functional']['subjects']}
    semantic_units = {s['unit'] for s in specs if s['category'] == 'semantic'}
    seen = set()
    for unit in units:
        base = '$RUN_ROOT/' + unit['case']; directory = '$RUN_ROOT/' + unit['id']; source = directory + '/generated.vive'
        options = ['--core-library', '$VIVE_ROOT/' + source_plan['providers'][unit['provider']]['source'], '--core-query', 'compiled', '--lake', tools['lake']]
        if unit['case'] not in seen:
            seen.add(unit['case']); case = cases[unit['case']]
            same(case['files'], unit['files'], 'changed Source files')
            checked = decode(command(unit['case'] + '-check', [tools['python'], '$VIVE_ROOT/surface/vive', 'check', base + '/source.vive', *options]))
            same(case['check'], checked, 'Source check summary differs')
            require(checked['status'] == 'checked' and checked['profile'] == 'scalar-0-readonly-host' and
                    checked['core_admission'] == 'not-run' and type(checked['functions']) is int and checked['functions'] > 0, 'Source admission missing')
            api = decode(command(unit['case'] + '-api', [tools['python'], '$VIVE_ROOT/surface/vive', 'api', base + '/source.vive', '--entry', 'run', *options]))
            same(api, runtime.expected_api(unit, source_plan), 'Source API changed'); same(case['api'], api, 'API summary differs')
        same(command(unit['id'] + '-emit', [tools['python'], '$VIVE_ROOT/surface/vive', 'emit-core-export', base + '/source.vive', '--entry', 'run',
             '--calls', unit['style'], '--export-name', runtime.SYMBOL, '--output', source, '--map', directory + '/source-map.json', *options]), '', 'unexpected emit stdout')
        original = originals[unit['id']]
        require(type(original['core']) is str and original['core'].strip(), 'missing original Core')
        mapping = original['source_map']
        require(type(mapping) is dict and mapping.get('source') == 'source.vive' and type(mapping.get('mappings')) is list and mapping['mappings'], 'missing Source map')
        require(all(type(row.get(k)) is int and row[k] > 0 for row in mapping['mappings'] for k in ('core_line', 'line', 'column')), 'bad source location')
        require(command(unit['id'] + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source]).startswith('checked '), 'original Core refused')
        snapshot = decode(command(unit['id'] + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source]))
        same(snapshot, original['snapshot'], 'original snapshot summary differs')
        runtime.check_snapshot(snapshot, source, [[source, original['core']], *runtime.provider_sources(unit['provider'], source_plan)], unit, source_plan)
        expected_imports = imports(original['core'], source, data['artifacts_relative'])
        same(original['imports'], expected_imports, 'original import binding differs')
        same([r['target'] for r in expected_imports], ['$VIVE_ROOT/' + source_plan['providers'][unit['provider']]['source']], 'wrong original provider target')
        if unit['id'] in semantic_units:
            rust = command(unit['id'] + '-original-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', source, runtime.SYMBOL], cwd='$VIVE_ROOT/core')
            same(rust, old_subjects[unit['id']]['generated_rust'], 'fresh original Rust differs: new functional replay required')
            same(original['rust'], rust, 'original Rust summary differs')
        else:
            require('rust' not in original, 'unplanned ABI/nominal original export')
    wanted_observations = []
    for spec in specs:
        unit = unit_map[spec['unit']]; original = originals[unit['id']]; artifact = mutants[spec['id']]
        directory = '$RUN_ROOT/' + unit['id']; source = directory + '/' + spec['control']['id'] + '.vive'
        changed, edit = mutate(original['core'], original['snapshot']['interface'], spec, unit)
        same(artifact['category'], spec['category'], 'mutant category differs')
        same(artifact['core'], changed, 'mutation differs from exact single edit'); same(artifact['edit'], edit, 'edit anchor differs')
        same(artifact['imports'], imports(changed, source, data['artifacts_relative']), 'mutant import binding differs')
        same(artifact['imports'], original['imports'], 'same-directory mutation changed import resolution')
        if spec['category'] == 'nominal':
            diagnostic = command(spec['id'] + '-refuse', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source], code=1)
            require('expected Order, found Index' in diagnostic, 'wrong nominal rejection')
            same(artifact['diagnostic'], diagnostic, 'nominal diagnostic summary differs')
            require(set(artifact) == {'id', 'category', 'core', 'edit', 'imports', 'diagnostic'}, 'refused mutant acquired execution artifacts')
            continue
        require(command(spec['id'] + '-admit', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source]).startswith('checked '), 'mutant not actually admitted')
        snapshot = decode(command(spec['id'] + '-snapshot', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source]))
        same(snapshot, artifact['snapshot'], 'mutant snapshot summary differs')
        require(type(snapshot['version']) is int and snapshot['version'] == 1, 'bad mutant snapshot version')
        same(snapshot['entry'], source, 'wrong mutant snapshot entry')
        same(snapshot['sources'], [[source, changed], *runtime.provider_sources(unit['provider'], source_plan)], 'mutant source closure changed')
        same(snapshot['interface'], changed_interface(original['snapshot']['interface'], spec), 'mutant ABI/metadata differs from authored change')
        if spec['category'] == 'abi':
            require(set(artifact) == {'id', 'category', 'core', 'edit', 'imports', 'snapshot'}, 'ABI drift acquired execution artifacts')
            continue
        rows = selected_rows(contracts, spec, unit); execution = directory + '/' + spec['control']['id']
        same(artifact['reference_inputs'], reference_inputs(rows), 'mutant input tape differs')
        expected = expected_reference(rows)
        actual = decode(command(spec['id'] + '-reference', [tools['lake'], 'env', 'lean', '--run',
             '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean', source, execution + '/reference-inputs.json'], cwd='$VIVE_ROOT/core'))
        same(actual, expected, 'wrong changed/sibling Reference answer'); same(artifact['reference'], actual, 'Reference summary differs')
        rust = command(spec['id'] + '-export', ['$VIVE_ROOT/core/tools/rust_host.py', 'export', source, runtime.SYMBOL], cwd='$VIVE_ROOT/core')
        require(bool(rust.strip()), 'empty mutant Rust'); same(artifact['rust'], rust, 'mutant Rust summary differs')
        same(artifact['observer'], observer(unit, rows), 'input-only Rust observer changed')
        binary = execution + '/O3.bin'
        same(command(spec['id'] + '-build', [tools['rustc'], '--edition=2021', '--target', tools['target'], '-C', 'opt-level=3',
             '-Dwarnings', execution + '/observer.rs', '-o', binary]), '', 'unexpected rustc stdout')
        for index, row in enumerate(rows):
            key = (spec['id'], row['id']); wanted_observations.append(key)
            require(key in observations, 'missing mutation native observation')
            actual = decode(command(spec['id'] + '-' + row['id'], [binary, str(index)]))
            expected = expected_native(row); same(actual, expected, 'wrong changed/sibling native answer')
            same(observations[key], dict(mutant=spec['id'], id=row['id'], role=row['role'],
                 inputs={k: row[k] for k in ('order', 'index') if k in row}, original=row['original'], expected=expected, actual=actual),
                 'native witness summary differs')
    for identity in providers:
        source = '$VIVE_ROOT/' + source_plan['providers'][identity]['source']
        snapshot = decode(command(identity + '-snapshot-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', source]))
        same(providers[identity]['after'], snapshot, 'final provider summary differs')
        same(snapshot, providers[identity]['before'], 'provider changed during campaign')
    same(list(commands), wanted, 'actor coverage/order differs'); same(len(commands), 149, 'wrong actor count')
    same(list(observations), wanted_observations, 'native witness coverage/order differs')
    obligations = git_obligations(data, contracts)
    same(len(data['git_commands']), len(obligations), 'missing/extra Git guards')
    for index, (row, (argv, stdout)) in enumerate(zip(data['git_commands'], obligations)):
        same(row['label'], 'git-' + str(index), 'misordered Git guard')
        same(_command(row, ['git', *argv]), stdout, 'wrong Git guard/source binding')
    cleanup = data['cleanup']
    wanted_paths = ['$RUN_ROOT/' + s['unit'] + '/' + s['control']['id'] + '/O3.bin' for s in specs if s['category'] == 'semantic']
    same([r['path'] for r in cleanup], wanted_paths, 'wrong owned binary cleanup set')
    for row in cleanup:
        require(row['removed'] is True and row['active_consumers'] == [] and type(row['recovered_allocated_bytes']) is int and
                row['recovered_allocated_bytes'] >= 0, 'owned Rust binary not safely retired')
    same(data['recovered_allocated_bytes'], sum(r['recovered_allocated_bytes'] for r in cleanup), 'wrong cleanup byte sum')
    return dict(original_core_admissions=14, admitted_abi_controls=4, admitted_semantic_mutants=10,
                nominal_refusals=2, reference_observations=14, native_observations=14,
                original_exports=10, mutant_exports=10, rust_builds=10, commands=149)
