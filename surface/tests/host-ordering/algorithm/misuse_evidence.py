"""Frozen binding refusals and a separate direct-Core ordinary-error receipt."""
from copy import deepcopy
from functools import lru_cache
from importlib import import_module
from pathlib import PurePosixPath
import json
import posixpath
import re

base = import_module('surface.tests.host-ordering.algorithm.evidence')
targets = import_module('surface.tests.host-ordering.check_targets')
rt = base.rt
require, same, decode, unique = rt.require, rt.same, rt.decode, rt.unique
ROOT, CORE, BASE = base.ROOT, base.CORE, base.BASE
PLAN, SOURCE = BASE + 'misuse-source-plan.json', BASE + 'accessor-wrappers.vive'
PROVIDER, HOST, OLD, BEHAVIOR = base.PROVIDER, base.HOST, base.OLD_PLAN, base.BEHAVIOR
FREEZES = {PLAN: 'be1b6d4451efa4d89e029cb391718394c1fdb446', base.PLAN: base.FREEZES[base.PLAN],
    SOURCE: '2d069a776f8e3a7a5f79813207676d929a9eeb8e', PROVIDER: base.FREEZES[PROVIDER],
    HOST: base.FREEZES[HOST], OLD: base.FREEZES[OLD], BEHAVIOR: base.FREEZES[BEHAVIOR],
    BASE + 'accessor-source-plan.json': '8151c063337ddf4ce80d449cad6d1de76431e447'}
DEPENDENCIES = tuple(dict.fromkeys((*base.DEPENDENCIES, *FREEZES,
    'surface/tests/host-ordering/check_targets.py', BASE + 'misuse_evidence.py', BASE + 'run_misuse.py')))
INITIALIZERS = base.INITIALIZERS
COUNTS = dict(commands=42, source_refusals=24, core_admissions=8, provider_snapshots=8,
              reference_observations=1, native_observations=0, rust_builds=0)
PASSED = 'passed-three-binding-refusals-and-direct-Core-word-boundary'


@lru_cache(maxsize=8)
def frozen(path):
    require(path in FREEZES, 'unreviewed misuse source')
    return rt.git_read('show', FREEZES[path] + ':' + path)


def contracts(): return [decode(frozen(p)) for p in (PLAN, OLD, BEHAVIOR)]


def relative_root(value):
    require(type(value) is str, 'missing artifact path')
    p = PurePosixPath(value)
    require(not p.is_absolute() and p.as_posix() == value and len(p.parts) > 1 and p.parts[0] == '.local' and
            all(re.fullmatch('[A-Za-z0-9_.-]+', s) and s not in ('.', '..') for s in p.parts), 'unsafe artifact path')
    return p


def fixture(case, plan, relative):
    source, provider = frozen(SOURCE), frozen(PROVIDER)
    source_delta, core_delta = case['source_delta'], case['core_delta']
    if source_delta is not None:
        before, after = source_delta['before'] + '\n', source_delta['after'] + '\n'
        require(source.count(before) == 1, 'ambiguous Source prototype')
        source = source.replace(before, after, 1)
    subject = plan['subject']; block = subject['header_before'] + '\n' + subject['body_before'] + 'end\n'
    require(provider.count(block) == 1, 'changed selected provider procedure')
    if core_delta is not None:
        same(core_delta['header_before'], subject['header_before'], 'different Core mutation header')
        provider = provider.replace(block, core_delta['header_after'] + '\n' + core_delta['body_after'] + 'end\n', 1)
    old_import = 'import ../../../../core/bench/defradb-ordering/host.vive\n'
    require(provider.count(old_import) == 1, 'ambiguous provider import')
    directory = relative_root(relative) / case['id']
    target = posixpath.relpath(HOST, directory.as_posix())
    same(posixpath.normpath(posixpath.join(directory.as_posix(), target)), HOST, 'import retargeted')
    provider = provider.replace(old_import, 'import ' + target + '\n', 1)
    return dict(id=case['id'], source=source, provider=provider, source_path='$RUN_ROOT/' + case['id'] + '/source.vive',
        provider_path='$RUN_ROOT/' + case['id'] + '/provider.vive',
        changes=dict(source=deepcopy(source_delta), core=deepcopy(core_delta), original_body=subject['body_before'],
                     original_import=old_import.strip(), relative_import='import ' + target, resolved_host='$VIVE_ROOT/' + HOST))


def publications(plan):
    result = []
    for case in plan['refusal_cases']:
        for operation in plan['publication_matrix']['operations']:
            name = operation['command'] + ('-' + operation['calls'] if 'calls' in operation else '')
            for state in plan['publication_matrix']['states']:
                result.append(dict(id=case['id'] + '-' + name + '-' + state, case=case['id'], operation=operation,
                                   state=state, directory=case['id'] + '/' + name + '-' + state))
    require(len(result) == 24 and len({r['id'] for r in result}) == 24, 'wrong refusal matrix')
    return result


def expected_tree(item, plan):
    root = '$RUN_ROOT/' + item['id']
    rows = [dict(path='.', resolved=root, kind='directory', mode='0750')]
    for name, text in (('source.vive', item['source']), ('provider.vive', item['provider'])):
        rows.append(dict(path=name, resolved=root + '/' + name, kind='regular-file', mode='0640', hex=text.encode().hex()))
    for pub in publications(plan):
        if pub['case'] != item['id']: continue
        directory = pub['directory'].split('/', 1)[1]
        rows.append(dict(path=directory, resolved=root + '/' + directory, kind='directory', mode='0750'))
        for name, state in plan['publication_matrix'][pub['state']].items():
            if state['kind'] == 'regular-file':
                path = directory + '/' + name
                rows.append(dict(path=path, resolved=root + '/' + path, kind='regular-file', mode=state['mode'], hex=state['utf8'].encode().hex()))
    return sorted(rows, key=lambda r: r['path'])


def expected_products(pub, plan):
    result = {}
    for name, state in plan['publication_matrix'][pub['state']].items():
        row = dict(path='.', resolved='$RUN_ROOT/' + pub['directory'] + '/' + name, kind=state['kind'])
        if state['kind'] == 'regular-file': row.update(mode=state['mode'], hex=state['utf8'].encode().hex())
        result[name] = [row]
    return result


def direct_inputs(plan, behavior):
    row = plan['direct_core_sibling']; original = next(r for r in behavior['cases'] if r['id'] == row['input'])
    same(original['order'], row['original_order'], 'direct sibling changed original host')
    return [dict(id=row['id'], procedure=row['procedure'], inputs=[rt.transport.host_order(original['order']),
                  dict(kind='word', value=row['words']['condition'])])]


def check_reference(answer, plan, behavior):
    row = plan['direct_core_sibling']; require(type(answer) is list and len(answer) == 1, 'wrong direct reference count')
    actual = answer[0]
    same({k: actual[k] for k in ('id', 'ok', 'words', 'fault')}, dict(id=row['id'], **row['expected_reference']), 'wrong direct ordinary error')
    same(actual['byte_regions'], rt.transport.text_regions(direct_inputs(plan, behavior)[0]['inputs']), 'changed host byte regions')
    for key in ('allocations', 'owners_created', 'elements_held'):
        require(type(actual[key]) is int and actual[key] >= 0, 'invalid observed resource count')
    require(type(actual['owners_released']) is list and all(type(v) is int and v >= 0 for v in actual['owners_released']), 'invalid observed released owners')


def check_snapshot(snapshot, old_plan, case=None, item=None):
    require(type(snapshot['version']) is int and snapshot['version'] == 1, 'invalid snapshot version')
    entry = item['provider_path'] if item else '$VIVE_ROOT/' + PROVIDER
    text = item['provider'] if item else frozen(PROVIDER)
    same(snapshot['entry'], entry, 'wrong provider entry')
    same(snapshot['sources'], [[entry, text], ['$VIVE_ROOT/' + HOST, frozen(HOST)]], 'wrong ordered provider closure')
    interface = deepcopy(snapshot['interface'])
    if case:
        procedures = unique(interface['procedures'], lambda r: r['name'], 'provider procedure')
        proc = procedures['host_order_desc']; selected = case['checked_core_selected']; fs = proc['formals']
        types = [{'kind': 'host-record', 'name': 'Order'}, {'kind': selected['input_types'][1]}, {'kind': 'word'}]
        same([f['name'] for f in fs], [*selected['input_names'], 'result'], 'changed selected formal names')
        same([f['ty'] for f in fs], types, 'wrong selected formal types')
        same([(f['entry'], f['ok'], f['err']) for f in fs], [(True, True, True), (True, True, True),
            (selected['result']['entry'], selected['result']['ok'], selected['result']['err'])], 'wrong selected exit masks')
        require(all(f.get('valueInput') is True for f in fs[:2]), 'selected inputs lost val')
        # Normalize only the two independently checked variant facts, then reuse
        # the full six-procedure/schema check for everything else.
        fs[1]['ty'] = {'kind': 'word'}; fs[2]['err'] = False
    base.check_provider(interface, old_plan)
    for proc in interface['procedures']:
        if proc['name'] in base.SIGNATURES:
            require(proc['formals'][-1].get('valueInput', False) is False, 'vacant result changed to val input')


def obligations(data, plan):
    tools = data['tools']; result = []
    def add(label, argv, kind, cwd='$VIVE_ROOT', **facts): result.append(dict(label=label, argv=argv, kind=kind, cwd=cwd, **facts))
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'lean', '$VIVE_ROOT/core')
    original = '$VIVE_ROOT/' + PROVIDER
    add('original-admit-before', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', original], 'admit')
    add('original-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', original], 'snapshot')
    for case in plan['refusal_cases']:
        identity = case['id']; provider = '$RUN_ROOT/' + identity + '/provider.vive'; source = '$RUN_ROOT/' + identity + '/source.vive'
        add(identity + '-admit-before', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit', case=case)
        add(identity + '-before', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'snapshot', case=case)
        for pub in publications(plan):
            if pub['case'] != identity: continue
            op = pub['operation']; directory = '$RUN_ROOT/' + pub['directory']
            argv = [tools['python'], '$VIVE_ROOT/surface/vive', op['command'], source, '--entry', 'read_order_desc',
                '--core-library', provider, '--core-query', 'compiled', '--lake', tools['lake'],
                '--output', directory + '/product.keep', '--map', directory + '/product.map']
            if 'calls' in op: argv += ['--calls', op['calls']]
            add(pub['id'], argv, 'refusal', case=case, publication=pub)
        add(identity + '-admit-after', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', provider], 'admit', case=case)
        add(identity + '-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', provider], 'snapshot', case=case)
    add('direct-reference', [tools['lake'], 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/host-ordering/HostReference.lean',
        original, '$RUN_ROOT/direct-inputs.json'], 'reference', '$VIVE_ROOT/core')
    add('original-admit-after', ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', original], 'admit')
    add('original-after', ['$VIVE_ROOT/core/.lake/build/bin/declarations', '--snapshot', original], 'snapshot')
    require(len(result) == 42, 'changed misuse actor program')
    return result


def check_output(spec, row, plan, old_plan, behavior, fixtures):
    kind = spec['kind']; require(type(row.get('returncode')) is int and 'outcome' not in row, 'unfinished actor')
    require(type(row.get('stdout')) is str and type(row.get('stderr')) is str, 'lost actor streams')
    if kind == 'refusal':
        wanted = spec['case']['expected']; same(row['returncode'], wanted['exit_code'], 'wrong refusal exit')
        same(row['stdout'], wanted['stdout'], 'refusal published stdout')
        error = decode(row['stderr']); same(error['status'], wanted['status'], 'wrong refusal status')
        same(error['diagnostic']['code'], wanted['diagnostic_code'], 'wrong binding diagnostic')
        same(row['products_before'], expected_products(spec['publication'], plan), 'wrong initial publication state')
        same(row['products_after'], row['products_before'], 'refusal changed output/map')
    else:
        same(row['returncode'], 0, 'Core/tool failure is not a Source detection'); same(row['stderr'], '', 'unexpected tool stderr')
        if kind == 'lean': require(row['stdout'].startswith('Lean (version '), 'missing Lean identity')
        elif kind == 'admit': require(row['stdout'].startswith('checked '), 'missing Core admission')
        elif kind == 'snapshot':
            case = spec.get('case'); check_snapshot(decode(row['stdout']), old_plan, case, fixtures[case['id']] if case else None)
        elif kind == 'reference': check_reference(decode(row['stdout']), plan, behavior)


def git_obligations(data):
    rev, build = data['source_revision'], data['core_tools_built_from']
    head = (['rev-parse', 'HEAD'], rev + '\n'); status = (['status', '--porcelain', '--', *DEPENDENCIES, *INITIALIZERS], '')
    rows = [head, (['rev-parse', '--verify', build + '^{commit}'], build + '\n'), head, status,
            (['diff', build, rev, '--', 'core'], ''), (['check-ignore', data['artifacts_relative']], data['artifacts_relative'] + '\n')]
    rows += [(['rev-parse', rev + ':' + p], data['source_objects'][p] + '\n') for p in DEPENDENCIES]
    rows += [(['show', r + ':' + p], frozen(p)) for p, r in FREEZES.items()]
    for _ in range(42): rows += [head, status, head, status]
    return [*rows, head, status]


def validate_report(data, plan, old_plan, behavior):
    try: return _validate(data, plan, old_plan, behavior)
    except (KeyError, TypeError, IndexError, StopIteration, RuntimeError) as error:
        raise ValueError('malformed misuse receipt: ' + str(error)) from error


def _validate(data, plan, old_plan, behavior):
    same(data['status'], PASSED, 'incomplete misuse gate'); same(data['coverage'], COUNTS, 'wrong refusal/runtime accounting')
    for value, path in ((plan, PLAN), (old_plan, OLD), (behavior, BEHAVIOR)): same(value, decode(frozen(path)), 'changed frozen contract')
    same(data['contracts'], dict(plan=plan, source_plan=old_plan, behavior=behavior), 'wrong retained contracts')
    same(data['freezes'], [dict(path=p, revision=r) for p, r in FREEZES.items()], 'wrong frozen pins')
    require(data['source_runtime_execution'] is False and data['native_execution'] is False and
            data['reference_execution'] is True and data['artifacts_verified'] is True, 'wrong execution scope')
    same(data['initializers_before'], [dict(path=p, present=False) for p in INITIALIZERS], 'unreviewed initializer')
    same(data['initializers_after'], data['initializers_before'], 'initializer appeared')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(data[key]) is str and re.fullmatch('[0-9a-f]{40}', data[key]) is not None, 'nonimmutable source/tool pin')
        same(rt.git_read('rev-parse', '--verify', data[key] + '^{commit}').strip(), data[key], 'unknown source/tool pin')
    same(rt.git_read('diff', data['core_tools_built_from'], data['source_revision'], '--', 'core'), '', 'Core differs from actual build')
    relative_root(data['artifacts_relative']); same(sorted(data['source_objects']), sorted(DEPENDENCIES), 'wrong dependencies')
    for p in DEPENDENCIES: same(rt.git_read('rev-parse', data['source_revision'] + ':' + p).strip(), data['source_objects'][p], 'wrong dependency object')
    same(data['fixtures'], [fixture(c, plan, data['artifacts_relative']) for c in plan['refusal_cases']], 'changed fixture/body/import')
    fixtures = {f['id']: f for f in data['fixtures']}; same(data['direct_inputs'], direct_inputs(plan, behavior), 'wrong direct host/word tape')
    protected = data['protection']; same(sorted(protected), ['direct_inputs', 'fixtures', 'originals'], 'wrong protected set')
    same(sorted(protected['originals']), sorted([SOURCE, PROVIDER, HOST]), 'wrong original source protection')
    for p, rows in protected['originals'].items():
        require(type(rows) is list and len(rows) == 1, 'wrong original file observation'); row = rows[0]
        same({k: row[k] for k in ('path', 'resolved', 'kind', 'hex')}, dict(path='.', resolved='$VIVE_ROOT/' + p, kind='regular-file', hex=frozen(p).encode().hex()), 'changed original source')
        require(type(row['mode']) is str and re.fullmatch('[0-7]{4}', row['mode']) is not None, 'missing original mode')
    same(protected['fixtures'], {f['id']: expected_tree(f, plan) for f in data['fixtures']}, 'wrong full fixture/product trees')
    same(protected['direct_inputs'], [dict(path='.', resolved='$RUN_ROOT/direct-inputs.json', kind='regular-file', mode='0640',
        hex=(json.dumps(data['direct_inputs']) + '\n').encode().hex())], 'wrong protected direct tape')
    tools = data['tools']; require(set(tools) == {'python', 'lake'} and all(type(v) is str and v for v in tools.values()), 'missing tool paths')
    expected_paths = dict(**tools, vive='$VIVE_ROOT/core/.lake/build/bin/vive', declarations='$VIVE_ROOT/core/.lake/build/bin/declarations')
    same(sorted(data['tool_state']), sorted(expected_paths), 'wrong executable protection')
    for name, state in data['tool_state'].items():
        same(sorted(state), sorted(['path', 'canonical', 'kind', 'mode', 'device', 'inode', 'size', 'mtime_ns']), 'incomplete executable stat')
        same(state['path'], expected_paths[name], 'wrong protected executable'); same(state['kind'], 'regular-file', 'nonregular executable')
        require(type(state['canonical']) is str and state['canonical'], 'missing canonical executable')
        require(type(state['mode']) is str and re.fullmatch('[0-7]{4}', state['mode']) is not None and int(state['mode'], 8) & 0o111, 'nonexecutable mode')
        require(all(type(state[k]) is int and state[k] >= 0 for k in ('device', 'inode', 'size', 'mtime_ns')), 'invalid executable stat')
    specs = obligations(data, plan); records = unique(data['commands'], lambda r: r['label'], 'misuse actor')
    same(list(records), [s['label'] for s in specs], 'missing/duplicate/misordered actor')
    for spec in specs:
        row = records[spec['label']]; same(row['argv'], spec['argv'], 'wrong actor argv'); same(row['cwd'], spec['cwd'], 'wrong actor cwd')
        same(row['protected_before'], protected, 'protected state changed before actor'); same(row['protected_after'], protected, 'protected state changed after actor')
        same(row['tools_before'], data['tool_state'], 'executable changed before actor'); same(row['tools_after'], data['tool_state'], 'executable changed after actor')
        check_output(spec, row, plan, old_plan, behavior, fixtures)
    same(data['direct_reference'], decode(records['direct-reference']['stdout']), 'direct raw/summary mismatch')
    for name in ('original', *fixtures): same(decode(records[name + '-before']['stdout']), decode(records[name + '-after']['stdout']), 'provider changed')
    guards = git_obligations(data); require(len(data['git_commands']) == len(guards), 'missing Git guards')
    for i, (row, (argv, stdout)) in enumerate(zip(data['git_commands'], guards)):
        require(row['label'] == 'git-' + str(i) and type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row, 'failed/misordered guard')
        same(row['argv'], ['git', *argv], 'wrong guard argv'); same(row['cwd'], '$VIVE_ROOT', 'wrong guard cwd')
        same(row['stdout'], stdout, 'wrong guard output'); same(row['stderr'], '', 'lost guard stderr')
    return deepcopy(COUNTS)
