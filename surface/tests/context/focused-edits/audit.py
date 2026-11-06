#!/usr/bin/env python3
"""Offline saved edited-program receipt reader; Git/file reads, no target launches."""
import argparse
import ast
from copy import deepcopy
from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import posixpath
import re
import signal
import stat
import subprocess
import sys
from types import ModuleType, SimpleNamespace

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / 'AGENTS.md').is_file() and (p / 'surface/vive').is_file())
PRODUCER = 'bc47d6de5849b16c0bd3bdfdb6d664113cb440a1'
SOURCE = '6a7f3830568132c2a3f2b62048d32d1a43cfe4a6'
PLAN = '883c45a7edcd1c9130f96296528a78725d10c8a4'
CORE_PACKET = 'c3536d893cb593494159e5b76d5b5329f6f5a9f2'
BUILD = '63560fe1d9c00933ff1e4430c1f282fa4c1f58e6'
CORE_TREE = 'f25b8ddd32e7e835a79a28dd756f4694e100454e'
ADAPTER = '5d082c9142a4f1dfafbf8233c9741bfcb844e050'
TRANSPORT = 'd9cefe1b98b08d908433bfe20e99a087be62404a'
HERE = 'surface/tests/context/focused-edits/'
OLD = 'surface/tests/resources/count-iteration/'
ADIR = 'surface/authoring/count-resource/'
SCOPES = OLD + 'scopes/'
CODEC = SCOPES + 'runtime_codecs.py'
LATCH = 'surface/tests/count-iteration/latch/runtime.py'
POSITIVE = ADIR + 'runtime.py'
MODES = dict(O0=['-O0'], O2=['-O2'], sanitized=['-O1', '-g', '-fsanitize=address,undefined',
             '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'])
SAN = dict(ASAN_OPTIONS='detect_leaks=1:halt_on_error=1:abort_on_error=1',
           UBSAN_OPTIONS='halt_on_error=1:print_stacktrace=1')
_GIT = {}


def need(value, message):
    if not value:
        raise ValueError(message)


def same(a, b, message):
    def equal(x, y):
        if type(x) is not type(y):
            return False
        if isinstance(x, dict):
            return x.keys() == y.keys() and all(equal(x[k], y[k]) for k in x)
        if isinstance(x, (list, tuple)):
            return len(x) == len(y) and all(equal(v, w) for v, w in zip(x, y))
        return x == y
    need(equal(a, b), message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def decode(raw, floats=False):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def bad(value):
        raise ValueError('unsupported JSON number: ' + value)
    def floating(value):
        number = float(value)
        need(floats and math.isfinite(number), 'nonfinite/unexpected JSON float')
        return number
    return json.loads(raw, object_pairs_hook=pairs, parse_float=floating, parse_constant=bad)


def git(*args):
    need(args[0] in ('show', 'rev-parse'), 'offline reader permits only Git source reads')
    if args not in _GIT:
        done = subprocess.run(['git', *args], cwd=ROOT, capture_output=True, timeout=60)
        need(done.returncode == 0 and not done.stderr, 'Git source read failed')
        _GIT[args] = done.stdout.decode('utf-8')
    return _GIT[args]


def frozen(pin, path, expected=None):
    text = git('show', pin + ':' + path)
    if expected is not None:
        same(blob(text.encode()), expected, 'wrong independently addressed Git source: ' + path)
    return text


def pure(pin, path, names, namespace):
    """Compile only an explicit reviewed list of pure data/check definitions.

    No producer module imports, classes, main/setup, compiler or provider program
    are evaluated. Selected checks may use stdlib imports. Definitions come from
    immutable Git, never offered receipt code.
    """
    nodes = ast.parse(frozen(pin, path)).body
    selected = []
    for name in names:
        found = [node for node in nodes if isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name == name]
        need(len(found) == 1, 'missing/ambiguous pure function: ' + name)
        selected += found
    exec(compile(ast.Module(body=selected, type_ignores=[]), 'git:' + pin + ':' + path, 'exec'), namespace)
    return SimpleNamespace(**namespace)


def helpers():
    namespace = dict(require=need, canonical=canonical, deepcopy=deepcopy, re=re)
    codec = pure(PRODUCER, CODEC, ['result_literal', 'reference_literal', 'lease_events',
        'native_literal', 'native_arguments', 'check_c_abi'], namespace)
    rt = pure(PRODUCER, OLD + 'runtime.py', ['relative', 'imported_paths', 'checked_sources', 'project_imports'],
              dict(require=need, same=same, posixpath=posixpath, PurePosixPath=PurePosixPath))
    reference_text = frozen(ADAPTER, OLD + 'reference.py')
    signatures = next(ast.literal_eval(n.value) for n in ast.parse(reference_text).body
        if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'SIGNATURES' for t in n.targets))
    tape = pure(PRODUCER, ADIR + 'negative/audit.py', ['scripted_provider'],
                dict(require=need, SIGNATURES=signatures))
    return SimpleNamespace(codec=codec, rt=rt, tape=tape)


def replace(text, changes):
    for change in changes:
        need(text.count(change['old']) == 1, 'ambiguous frozen Core replacement')
        text = text.replace(change['old'], change['new'], 1)
    return text


def edit(lines, changes):
    result = list(lines)
    for change in changes:
        number = change['line'] - 1
        need(type(change['line']) is int and 0 <= number < 53 and result[number] == change['old'],
             'wrong numbered Source anchor')
        need('\n' not in change['new'] and '\r' not in change['new'], 'Source edit changes line count')
        result[number] = change['new']
    same(len(result), 53, 'wrong Source53')
    return result


def rows(packet, originals):
    originals = {row['id']: row for row in originals['cases']}
    result = []
    for case in packet['cases']:
        for history in case['histories']:
            links = [history[key] for key in ('before_reuse', 'after_reuse') if key in history]
            need(not links or len(set(links)) == 1, 'mismatched original stimulus pointers')
            seed = originals[links[0]] if links else history
            controls = {**deepcopy(packet['controls_default']), **deepcopy(seed.get('control_changes', {}))}
            for edition in ('before', 'after'):
                if edition + '_reuse' in history:
                    answer = originals[history[edition + '_reuse']]
                    events = deepcopy(answer['events'])
                    acquired = int(events[0] == 'open:ok')
                    reads = sum(value.startswith('read:') for value in events)
                    closed = sum(value.startswith('close:') for value in events)
                    answer = dict(result=deepcopy(answer['result']), events=events,
                                  custody=[acquired, reads, closed, closed, 0])
                else:
                    answer = deepcopy(history.get(edition, history.get('both')))
                result.append(dict(id=history['id'], case=case['id'], edition=edition,
                    inputs=deepcopy(seed['inputs']), provider=deepcopy(controls), provider_kind='reader',
                    events=answer['events'], result=answer['result'],
                    custody=dict(zip(('acquisitions', 'read_attempts', 'close_attempts', 'finalizations', 'live'), answer['custody'])),
                    classification=history['classification']))
    same(len(result), 38, 'not19 paired histories')
    same(len({(row['id'], row['edition']) for row in result}), 38, 'duplicated paired history')
    return result


def interface(style=None):
    word, reader = dict(kind='word'), dict(kind='nominal', name='Reader', arguments=[])
    def formal(name, ty, mask, val=False):
        value = dict(name=name, ty=ty, entry=mask[0], ok=mask[1], err=mask[2], loanFrom=None)
        if val:
            value['valueInput'] = True
        return value
    def proc(name, formals):
        return dict(name=name, params=[], keyParams=[], orderParams=[], formals=formals)
    providers = [proc(name, [formal('resource', reader, mask), formal('data', word, [False, True, True])])
        for name, mask in [('open_reader', [False, True, False]), ('read_reader', [True, True, True]),
                           ('close_reader', [True, False, False])]]
    entries = []
    if style:
        for name in (('idle', 'run') if style == 'Core' else ('surface_export',)):
            names = ('limit', 'tag', 'payload') if style == 'Core' else ('v2', 'v0', 'v1')
            entries.append(proc(name, [formal(names[0], word, [True, True, True], style != 'shared'),
                formal(names[1], word, [False, True, False]), formal(names[2], word, [False, True, False])]))
    return dict(procedures=entries + providers, nominals=[dict(name='Reader', params=[], resource=True,
        hostOwned=False, anchor=None, constructible=False, fields=[])])


def model(data, h, mode):
    out, root = Path('$RUN_ROOT'), Path('$VIVE_ROOT')
    files = {}
    def bound(pin, path, expected=None):
        text = frozen(pin, path, expected)
        files[str(out / 'inputs' / pin / path)] = text
        return text
    packet = decode(bound(SOURCE, HERE + 'cases.json', '1fa1e9faa0b865c57f7440c22649c31ccf6c75df'))
    seed = packet['seed']
    oracle = decode(bound(seed['git'], seed['path'], seed['blob']))
    old = packet['original_histories']
    originals = decode(bound(old['git'], old['path'], old['blob']))
    plan = decode(bound(PLAN, HERE + 'runtime-plan.json', 'b71ccebf646f106a0620b2b718078277cf99dc12'))
    same([plan['Source_packet_revision'], plan['Core_packet_revision']], [SOURCE, CORE_PACKET], 'wrong plan pins')
    literal_rows = rows(packet, originals)
    same(originals['controls'], packet['controls_default'], 'changed common stimulus defaults')
    sources, scripts, units, source_units = [], {}, [], []
    for case in packet['cases']:
        before = edit(oracle['fixtures']['client.vive'], case['prepare'])
        after = edit(before, case['after'])
        for edition, lines in [('before', before), ('after', after)]:
            text = '\n'.join(lines) + '\n'
            relative = 'Source/' + case['id'] + '/' + edition + '.vive'
            path = out / relative
            files[str(path)] = text
            source_units.append(dict(case=case['id'], edition=edition, lines=53,
                bytes=len(text.encode()), blob=blob(text.encode()), path=relative))
            sources.append(dict(case=case['id'], edition=edition, path=path, text=text))
    same(source_units, plan['Source_units'], 'Source materializations differ from pre-target blobs')
    p = packet['provider']
    provider = out / 'provider.vive'
    provider_text = bound(p['git'], p['path'], p['blob'])
    files[str(provider)] = provider_text
    for path in (ADIR + 'adapters.py', OLD + 'reference.py'):
        files[str(out / 'adapter-tree' / path)] = frozen(ADAPTER, path)
    for path in (ADIR + 'observer.c', OLD + 'observer.c'):
        files[str(out / 'observer-tree' / path)] = bound(ADAPTER, path)
    transport = out / 'transport/result.c'
    files[str(transport)] = bound(TRANSPORT, SCOPES + 'transport/result.c', '94a05e098292bfd908679dcb59350cf491fa7280')
    controls, raw_leaves = [], []
    for row in literal_rows:
        key = canonical(row['provider'])
        if key not in scripts:
            ident = 'C%02d' % (len(scripts) + 1)
            text, changes = h.tape.scripted_provider(provider_text, row['provider'])
            path = out / 'scripts' / ident / 'provider.vive'
            files[str(path)] = text
            scripts[key] = dict(id=ident, path=path, controls=row['provider'])
            controls.append(dict(id=ident, value=row['provider']))
            raw_leaves.append(dict(id=ident, changes=changes))
    same(controls, plan['controls'], 'wrong13 literal scripted controls/order')
    grouped = []
    for case in packet['cases']:
        chosen = [row for row in literal_rows if row['case'] == case['id'] and row['edition'] == 'before']
        for key in dict.fromkeys(canonical(row['provider']) for row in chosen):
            grouped.append(dict(case=case['id'], control=scripts[key]['id'], histories=[dict(id=row['id'], inputs=row['inputs'])
                for row in chosen if canonical(row['provider']) == key]))
    same(grouped, plan['Reference_groups'], 'changed17 original Reference groups')
    base = bound(CORE_PACKET, HERE + 'core-controls/baseline.vive', '734fd5ec0083b2f939363657aef392b2f2fbf8d7')
    manifest = decode(bound(CORE_PACKET, HERE + 'core-controls/manifest.json', 'f2e9423a6cdef091251176f9bc82795e10fda621'))
    inventory = decode(bound(CORE_PACKET, HERE + 'core-controls/materialized.json', '7865c8383e6ac7fed074c9a1e2c74034c03c054c'))
    same(bound(CORE_PACKET, HERE + 'core-controls/provider.vive'), provider_text, 'Core provider differs')
    def unit(case, edition, style, path, declaring, source=None):
        selected = [row for row in literal_rows if row['case'] == case and row['edition'] == edition]
        ident = case + '-' + edition + '-' + style
        groups = []
        for key in dict.fromkeys(canonical(row['provider']) for row in selected):
            script = scripts[key]
            groups.append(dict(script=script, path=out / 'Reference' / ident / script['id'] / 'client.vive',
                rows=[row for row in selected if canonical(row['provider']) == key]))
        units.append(dict(id=ident, case=case, edition=edition, style=style, core=path, provider=declaring,
            source=source, entry='run' if style == 'Core' else 'surface_export', rows=selected,
            groups=groups, directory=out / 'native' / ident))
    rendered = {}
    for case in manifest['cases']:
        before = replace(base, case['prepare'])
        rendered[(case['id'], 'before')] = before
        rendered[(case['id'], 'after')] = replace(before, case['after'])
        if 'bad_neighbor' in case:
            rendered[(case['id'], 'bad')] = replace(before, case['bad_neighbor']['replace'])
    seen = set()
    for row in inventory['units']:
        key = (row['case'], row['kind'])
        need(key in rendered and key not in seen, 'duplicate/unexpected Core materialization')
        seen.add(key)
        text = rendered[key]
        same([len(text.encode()), blob(text.encode())], [row['bytes'], row['blob']], 'wrong corrected Core blob')
        path = out / 'Core' / row['case'] / (row['kind'] + '.vive')
        files[str(path)], files[str(path.parent / 'provider.vive')] = text, provider_text
        if row['kind'] != 'bad':
            unit(row['case'], row['kind'], 'Core', path, path.parent / 'provider.vive')
    same(seen, set(rendered), 'incomplete Core15')
    for source in sources:
        for style in ('inline', 'shared'):
            unit(source['case'], source['edition'], style,
                 out / 'units' / source['case'] / source['edition'] / style / 'generated.vive', provider, source)
    tools = data['tools']
    specs = []
    def add(label, kind, argv, **fields):
        specs.append(dict(label=label, kind=kind, argv=list(map(str, argv)), **fields))
    core = root / 'core/.lake/build/bin'
    surface = [tools['python'], *(['-O'] if mode == 'optimized' else []), root / 'surface/vive']
    def snapshot(label, path, subject, **fields):
        add(label + '-check', 'admit', [core / 'vive', 'check', path], **fields)
        add(label + '-snapshot', 'snapshot', [core / 'declarations', '--snapshot', path], path=str(path), subject=subject, **fields)
    options = ['--core-library', provider, '--lake', tools['lake'], '--core-query', 'compiled']
    add('cc-version', 'version', [tools['cc'], '--version'])
    add('lean-version', 'version', [tools['lake'], 'env', tools['lean'], '--version'], cwd=str(root / 'core'))
    snapshot('provider-before', provider, 'provider')
    for script in scripts.values():
        snapshot('script-' + script['id'], script['path'], 'provider')
    for source in sources:
        label = source['case'] + '-' + source['edition']
        add(label + '-Source-check', 'Source-check', [*surface, 'check', source['path'], *options])
        for selected in (False, True):
            add(label + '-api-' + str(selected), 'api', [*surface, 'api', source['path'], *options,
                *(['--entry', 'run'] if selected else [])], selected=selected)
    for item in units:
        ident, directory, source = item['id'], item['directory'], item['source']
        if source:
            add(ident + '-emit', 'emit', [*surface, 'emit-core-export', source['path'], '--entry', 'run',
                '--calls', item['style'], '--export-name', 'surface_export', '--output', item['core'],
                '--map', directory / 'map.json', *options], unit=ident)
        snapshot(ident, item['core'], 'client', unit=ident)
        for group in item['groups']:
            label = ident + '-' + group['script']['id']
            snapshot(label, group['path'], 'projection', unit=ident, group=group['script']['id'], project=True)
            add(label + '-Reference', 'Reference', [tools['lake'], 'env', tools['lean'], '--run',
                root / 'surface/tests/results/Reference.lean', group['path'], item['entry'],
                *(','.join(map(str, row['inputs'])) for row in group['rows'])], cwd=str(root / 'core'),
                unit=ident, group=group['script']['id'])
        export = [core / 'nativeC', 'export', item['core'], item['entry'], 'vive_r2_entry']
        source = next(s for s in sources if s['case'] == item['case'] and s['edition'] == item['edition'])
        for category, granted in [('missing', None), ('Source-path', source['path']), ('client-path', item['core'])]:
            add(ident + '-' + category + '-denied', 'grant-denial',
                [*export, *(['--trust-foreign-module', granted] if granted else [])], unit=ident, category=category)
        add(ident + '-export', 'export', [*export, '--trust-foreign-module', item['provider']], unit=ident)
        for profile, flags in MODES.items():
            binary = directory / (profile + '.bin')
            add(ident + '-' + profile + '-build', 'build', [tools['cc'], '-std=c11', *flags,
                '-Werror=implicit-function-declaration', '-Werror=incompatible-pointer-types', '-DVIVE_OBSERVER_REPORT',
                '-DVIVE_R2_INPUT_WORDS=1', '-I', root / 'core/runtime', directory / 'generated.c', transport,
                out / 'observer-tree' / ADIR / 'observer.c', '-o', binary], unit=ident, binary=str(binary))
            for i, row in enumerate(item['rows']):
                add(ident + '-' + profile + '-' + row['id'], 'native', [binary, *h.codec.native_arguments(row)],
                    unit=ident, history=row['id'], binary=str(binary), mode=profile, retire=i == len(item['rows']) - 1)
    snapshot('provider-after', provider, 'provider')
    same(len(specs), 1064, 'wrong independent actor plan')
    same(len({s['label'] for s in specs}), 1064, 'duplicate intended actor')
    expected_kinds = dict(version=2, admit=153, snapshot=153, **{'Source-check': 12},
        api=24, emit=24, Reference=102, **{'grant-denial': 108}, export=36, build=108, native=342)
    same({kind: sum(row['kind'] == kind for row in specs) for kind in expected_kinds}, expected_kinds,
         'wrong independently reconstructed actor kinds/counts')
    coverage = dict(Source_versions=12, Source_emission_styles=2, handwritten_Core_versions=12, exports=36,
        Reference_observations=114, Reference_batches=102, native_observations=342,
        C_builds_and_retirements=108, foreign_grant_denials=108)
    same(plan['counts_per_Python_mode'], coverage, 'wrong fixed coverage contract')
    return SimpleNamespace(packet=packet, rows=literal_rows, files=files, sources=sources, scripts=scripts,
        units=units, specs=specs, coverage=coverage, raw_leaves=raw_leaves)


def physical(artifacts, data, origin):
    old_out = origin / data['artifacts_relative']
    need(old_out.is_relative_to(origin / '.local') and '..' not in old_out.parts, 'unsafe original output basis')
    def norm(text):
        return text.replace(str(old_out), '$RUN_ROOT').replace(str(origin), '$VIVE_ROOT')
    def member(label):
        need(label.startswith('$RUN_ROOT/'), 'artifact outside retained run')
        relative = Path(label[len('$RUN_ROOT/'):])
        need(not relative.is_absolute() and '..' not in relative.parts, 'unsafe artifact traversal')
        path = artifacts / relative
        info = path.lstat()
        need(path.resolve() == path and stat.S_ISREG(info.st_mode), 'redirected/nonregular artifact')
        return path
    files, expected_paths = {}, {'$RUN_ROOT/report.json'}
    for row in data['files']:
        path = row['path']
        need(path not in files, 'duplicate retained file')
        actual = member(path)
        same([row['mode'], stat.S_IMODE(actual.lstat().st_mode)], ['0644', 0o644], 'wrong retained file mode')
        text = actual.read_bytes().decode('utf-8')
        same(norm(text), row['text'], 'physical retained artifact differs from report text')
        files[path] = row['text']
        expected_paths.add(path)
    for command in data['commands']:
        same(set(command['raw_streams']), {'stdout', 'stderr'}, 'missing complete raw stream pair')
        for channel in ('stdout', 'stderr'):
            saved = command['raw_streams'][channel]
            path = '$RUN_ROOT/streams/' + command['label'] + '/' + channel + '.bin'
            same(saved['path'], path, 'wrong raw stream path')
            raw = member(path).read_bytes()
            same([len(raw), blob(raw)], [saved['bytes'], saved['blob']], 'raw stream bytes/object changed')
            same(norm(raw.decode('utf-8')), command[channel], 'raw streams disagree with normalized command')
            expected_paths.add(path)
    names = ['fresh-Core-build.json', 'Reader-qualified.json', 'Result2-qualified.json']
    same([row['path'] for row in data['external_receipts']], ['$RUN_ROOT/prerequisites/' + name for name in names],
         'wrong prerequisite receipt inventory/order')
    receipts = {}
    for row, name in zip(data['external_receipts'], names):
        path = row['path']
        raw = member(path).read_bytes()
        # Row metadata is normalized inside report.json; physical receipt bytes are
        # preserved verbatim. Its reported size/blob were taken before normalization.
        same([len(raw), blob(raw)], [row['bytes'], row['blob']], 'prerequisite raw bytes/object changed')
        receipts[name] = decode(raw.decode(), floats=True)
        expected_paths.add(path)
    actual_paths = set()
    for path in artifacts.rglob('*'):
        need(path.resolve() == path and not path.is_symlink(), 'redirected member in retained tree')
        if path.is_file():
            actual_paths.add('$RUN_ROOT/' + path.relative_to(artifacts).as_posix())
        else:
            need(path.is_dir(), 'unexpected special file in successful runtime tree')
    same(actual_paths, expected_paths, 'unretained/remaining/missing physical artifact')
    return files, receipts, norm


def prerequisites(receipts, data, origin, norm):
    build = decode(norm(canonical(receipts['fresh-Core-build.json'])), floats=True)
    same([build[k] for k in ('status', 'revision', 'core_tree', 'exit_code', 'cwd', 'targets')],
         ['passed', BUILD, CORE_TREE, 0, '$VIVE_ROOT/core', ['vive', 'declarations', 'nativeC']], 'wrong actual build receipt')
    same(build['command'], [data['tools']['lake'], 'build', 'vive', 'declarations', 'nativeC'], 'wrong actual build command')
    same(build['tool_artifacts'], data['fresh_tool_artifacts'], 'recorded post-build ELF identities differ')
    approved = decode(frozen('41f1130b4f0c2076067a7b797e24324abb668a37',
        'docs/research/results/surface-custody-context/focused-edit-admission-summary.json'))
    same([[row['bytes'], row['blob']] for row in build['tool_artifacts']],
         [[row['bytes'], row['blob']] for row in approved['Core_build']['tool_artifacts']],
         'historical ELF bytes/blob pairs differ from independently committed build summary')
    same([r['path'] for r in build['tool_artifacts']], ['$VIVE_ROOT/core/.lake/build/bin/' + name
         for name in ('vive', 'declarations', 'nativeC')], 'wrong three actual ELF tools')
    for row in build['tool_artifacts']:
        values = row['identity']
        need(type(values) is list and len(values) == 6 and all(type(n) is int for n in values) and
             values[2] == row['bytes'] > 0 and stat.S_ISREG(values[5]) and values[5] & 0o111 and
             re.fullmatch('[0-9a-f]{40}', row['blob']), 'malformed historical ELF object/identity')
        same(data['tool_files'][row['path']], [*values[:4], stat.S_IMODE(values[5])], 'ELF/tool stat ledgers differ')
    # Recount prior raw-leaf and transport prerequisites using only their pure
    # saved-receipt checks; no old framework setup, compiler or native actor runs.
    reference_name = '_edited_audit_raw_reference'
    need(reference_name not in sys.modules, 'pure reference helper already loaded')
    reference = ModuleType(reference_name)
    reference.__file__ = 'git:' + ADAPTER + ':' + OLD + 'reference.py'
    sys.modules[reference_name] = reference
    try:
        exec(compile(frozen(ADAPTER, OLD + 'reference.py'), reference.__file__, 'exec'), reference.__dict__)
        adapter = pure(ADAPTER, ADIR + 'adapters.py', ['transform_provider'], dict(_legacy=reference))
        rt = SimpleNamespace(decode=decode, same=same, ENV=SAN)
        ns = dict(require=need, rt=rt, ROOT=origin, Path=Path, deepcopy=deepcopy, OLD=OLD, HERE=ADIR,
                  PROVIDER=OLD + 'preserved/provider.vive', PROFILE='cost-close-payload-v1', MODES=MODES)
        positive = pure(PRODUCER, POSITIVE, ['raw_leaf_projection', 'validate_adapter_receipt'], ns)
        pre = pure(PRODUCER, SCOPES + 'runtime_prerequisites.py', ['reader', 'transport'],
                   dict(require=need, READER_GATE=ADAPTER, TRANSPORT_GATE=TRANSPORT, signal=signal))
        reader = receipts['Reader-qualified.json']
        for path, text in reader['inputs'].items():
            same(text, frozen(ADAPTER, path), 'historical raw prerequisite input differs from exact Git')
        pre.reader(reader, positive, adapter, origin)
        constants = {}
        for node in ast.parse(frozen(TRANSPORT, SCOPES + 'transport/check.py')).body:
            if (isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and
                    node.targets[0].id in ('MODES', 'INPUTS', 'OUTPUTS')):
                constants[node.targets[0].id] = ast.literal_eval(node.value)
        transport = receipts['Result2-qualified.json']
        pre.transport(transport, SimpleNamespace(**constants), origin)
        commands = {row['label']: row for row in transport['commands']}
        need(all(type(row['returncode']) is int for row in commands.values()), 'Bool/noninteger transport exit')
        observed, refused = [], []
        for width in (1, 2, 3):
            for profile in constants['MODES']:
                for result_mode in (0, 1, 2, 3):
                    value = decode(commands[str(width) + '-' + profile + '-mode-' + str(result_mode)]['stdout'])
                    same(value, dict(ok=result_mode in (0, 3), calls=1, inputs=constants['INPUTS'][width],
                                     outputs=constants['OUTPUTS'][result_mode]), 'typed transport JSON values/types differ')
                    observed.append(dict(width=width, profile=profile, mode=result_mode, actual=value))
                refused += [dict(width=width, profile=profile, mode=result_mode)
                            for result_mode in {1: (4, 5), 2: (5,), 3: ()}[width]]
        same(transport['observations'], observed, 'typed transport observation ledger changed')
        same(transport['refused_padding'], refused, 'typed transport setup-refusal ledger changed')
    finally:
        sys.modules.pop(reference_name, None)


def audit(artifacts, origin, mode):
    need(artifacts.resolve() == artifacts and artifacts.is_dir(), 'canonical retained run directory required')
    need(origin.is_absolute() and str(origin) == posixpath.normpath(str(origin)), 'canonical original checkout basis required')
    report_path = artifacts / 'report.json'
    need(report_path.resolve() == report_path and stat.S_ISREG(report_path.lstat().st_mode), 'unsafe report')
    data = decode(report_path.read_bytes().decode(), floats=True)
    expected_keys = set(('format status phase source_revision fixture_revision core_tools_built_from tools '
        'artifacts_relative commands git_commands guards files cleanup retirement_inspection_retries failures '
        'first_failure source_inputs source_objects observations APIs validated_stages tool_files remaining_outputs '
        'environment counts_executed guard_elision_claim limits actual_core_tools_built_from core_tree python_optimize '
        'external_receipts projections raw_leaf_projections grant_refusals helper_inventory fresh_tool_artifacts '
        'build_correspondence literal_rows coverage planned_actors planned_actor_count unimplemented '
        'final_ELF_objects_rechecked recovered_bytes recovered_allocated_bytes').split())
    same(set(data), expected_keys, 'saved producer report key/authority scope changed')
    same([data.get(k) for k in ('format', 'status', 'phase', 'source_revision', 'fixture_revision',
        'core_tools_built_from', 'actual_core_tools_built_from', 'core_tree', 'python_optimize')],
        ['focused-edited-runtime/1', 'passed-focused-edited19-Source-Core-Reference-native', 'focused-edited-runtime',
         PRODUCER, SOURCE, BUILD, BUILD, CORE_TREE, int(mode == 'optimized')], 'wrong/partial producer or completed scope')
    same([data.get(k) for k in ('first_failure', 'failures', 'remaining_outputs')], [None, [], []], 'failed/incomplete runtime receipt')
    same(data.get('final_ELF_objects_rechecked'), True, 'final full ELF object check absent')
    frozen(PRODUCER, HERE + 'runtime.py', '99e50017509cffc8389145bd5b0ae40054bb7f61')
    limits = next(ast.literal_eval(node.value) for node in ast.parse(frozen(PRODUCER, HERE + 'runtime.py')).body
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'LIMITS' for t in node.targets))
    same(data['limits'], limits, 'ordinary-tool/source/native trust limits changed')
    same(data['unimplemented'], 'Atomic editor/refusal/facts/context/cost/static-parity gates; '
         'retained bad Core materializations have no runtime meaning.', 'open authority/static parity gates changed')
    same(data['build_correspondence'], 'Observed fresh build plus exact resulting ELF identities; '
         'not reproducible-build or executable/source proof.', 'build trust claim changed')
    same([data['guard_elision_claim'], data['counts_executed'], data['APIs']], [False, False, []], 'legacy nonclaim/empty API ledger changed')
    same(git('rev-parse', PRODUCER + ':core').strip(), CORE_TREE, 'wrong producing Core tree')
    h = helpers()
    m = model(data, h, mode)
    files, receipts, norm = physical(artifacts, data, origin)
    same(data['literal_rows'], m.rows, 'original/informed literal rows/classifications changed')
    same(data['planned_actors'], m.specs, 'offered actor plan differs from independent reconstruction')
    same(data['planned_actor_count'], 1064, 'wrong actor count claim')
    same(data['coverage'], m.coverage, 'wrong coverage claim')
    same(len(data['commands']), 1064, 'partial/extra actual actors')
    same(data['validated_stages'], [row['label'] for row in m.specs], 'missing/reordered validated stages')
    same([row['phase'] for row in data['guards']], ['initial', 'all-materializations-controls-and-actors-fixed-before-targets'] +
         [phase + ':' + row['label'] for row in m.specs for phase in ('before', 'after')] + ['final'], 'missing/reordered freshness guards')
    same(set(data['tools']), {'python', 'lake', 'lean', 'cc'}, 'wrong historical tool roles')
    need(all(type(value) is str and value and (value.startswith('/') or value.startswith('$VIVE_ROOT/'))
         for value in data['tools'].values()), 'unbound recorded executable path')
    same(set(data['tool_files']), set(data['tools'].values()) | {'$VIVE_ROOT/core/.lake/build/bin/' + name
         for name in ('vive', 'declarations', 'nativeC')}, 'tool identity role inventory changed')
    need(all(type(v) is list and len(v) == 5 and all(type(n) is int for n in v) and v[2] > 0 and v[4] & 0o111
         for v in data['tool_files'].values()), 'missing historical tool identities')
    env = data['environment']
    same({key: env[key] for key in (*SAN, 'LC_ALL', 'TZ')}, {**SAN, 'LC_ALL': 'C.UTF-8', 'TZ': 'UTC'}, 'sanitizer/locale boundary changed')
    need(set(env) <= {'PATH', 'HOME', 'LANG', 'LD_LIBRARY_PATH', 'TMPDIR', 'VIVE_LOOP_PROFILE', 'LC_ALL', 'TZ', *SAN}, 'unexpected actor environment')
    helper_paths = [HERE + 'runtime.py', LATCH, POSITIVE, OLD + 'runtime.py', 'surface/tests/cross_layer/processes.py', CODEC,
        OLD + 'contract.py', 'surface/tests/results/Reference.lean', SCOPES + 'runtime_prerequisites.py',
        SCOPES + 'transport/check.py', HERE + 'core-controls/check.py']
    same(data['helper_inventory'], helper_paths, 'producing helper inventory changed')
    bindings = [(PRODUCER, p) for p in helper_paths] + [(ADAPTER, ADIR + 'adapters.py'), (ADAPTER, OLD + 'reference.py')]
    bindings += [(TRANSPORT, SCOPES + 'transport/' + p) for p in ('check.py', 'driver.c', 'result.c')]
    same([(row['revision'], row['path']) for row in data['source_inputs']], bindings, 'source input bindings changed')
    for row in data['source_inputs']:
        text = frozen(row['revision'], row['path'])
        same([row['blob'], row['text']], [blob(text.encode()), norm(text)], 'Git-bound ordinary source bytes differ')
    same(data['source_objects'], {path: git('rev-parse', PRODUCER + ':' + path).strip()
         for path in ('core', 'surface/compiler', 'surface/tools', 'surface/vive')}, 'producing source objects changed')
    heads = full_status = 0
    for row in data['git_commands']:
        same(set(row), {'argv', 'cwd', 'timeout', 'outcome', 'returncode', 'stdout', 'stderr'}, 'Git observation shape changed')
        same([row['cwd'], row['timeout']], ['$VIVE_ROOT', 30], 'Git observation basis/budget changed')
        need(row['outcome'] == 'completed' and type(row['returncode']) is int and row['returncode'] == 0 and
             row['stderr'] == '' and row['argv'][0] == 'git' and row['argv'][1] in ('show', 'rev-parse', 'status'), 'failed/non-read-only producer Git observation')
        if row['argv'][1:] == ['rev-parse', 'HEAD']:
            same(row['stdout'], PRODUCER + '\n', 'producer HEAD changed')
            heads += 1
        elif row['argv'][1] == 'rev-parse':
            need(all(re.match(r'^[0-9a-f]{40}:', name) for name in row['argv'][2:]), 'mutable source object request')
            same(row['stdout'], norm(git(*row['argv'][1:])), 'recorded Git source object differs')
        elif row['argv'][1] == 'show':
            need(len(row['argv']) == 3 and re.match(r'^[0-9a-f]{40}:', row['argv'][2]), 'mutable/unbounded Git source read')
            same(row['stdout'], norm(git(*row['argv'][1:])), 'recorded Git source text differs')
        if row['argv'][1] == 'status':
            same(row['stdout'], '', 'producer recorded dirty sources')
            full_status += row['argv'][1:] == ['status', '--porcelain', '--untracked-files=normal']
    same(heads, len(data['guards']), 'HEAD guard count differs')
    same(full_status, len(data['guards']), 'whole-source clean guard count differs')
    for path, text in m.files.items():
        same(files[path], norm(text), 'frozen materialized source/provider/helper differs')
    expected_files = set(m.files)
    observations, projections, grants, retirements = [], [], [], []
    lookup = {u['id']: u for u in m.units}
    for spec, command in zip(m.specs, data['commands']):
        same(set(command), {'label', 'kind', 'argv', 'cwd', 'timeout', 'launcher_argv', 'environment',
             'outcome', 'returncode', 'stdout', 'stderr', 'raw_streams'}, 'actor record shape/authority changed')
        same([command[k] for k in ('label', 'kind', 'argv', 'cwd', 'timeout', 'launcher_argv', 'environment', 'outcome', 'returncode')],
            [spec['label'], spec['kind'], spec['argv'], spec.get('cwd', '$VIVE_ROOT'),
             300 if spec['kind'] in ('build', 'Reference') else 180,
             [data['tools']['python'], '$VIVE_ROOT/' + POSITIVE, '--_exec', *spec['argv']], env, 'completed',
             1 if spec['kind'] == 'grant-denial' else 0], 'actor attempt/completion/argv/env differs: ' + spec['label'])
        kind, text = spec['kind'], command['stdout']
        unit = lookup.get(spec.get('unit'))
        group = next((g for g in unit['groups'] if g['script']['id'] == spec.get('group')), None) if unit else None
        if kind == 'grant-denial':
            need(not text and 'requires host trust for declaring module ' + repr(str(unit['provider'])) in command['stderr'], 'wrong actual declaring-provider grant refusal')
            grants.append(dict(unit=unit['id'], category=spec['category']))
            continue
        same(command['stderr'], '', 'successful actor wrote stderr/sanitizer diagnostic')
        if kind == 'version':
            need(bool(text.strip()), 'missing tool version')
        elif kind == 'admit':
            need(text.startswith('checked '), 'missing actual Core admission')
        elif kind == 'Source-check':
            value = decode(text)
            same([value[k] for k in ('status', 'profile', 'core_admission')], ['checked', 'scalar-0', 'not-run'], 'Source check overclaims/rejects')
        elif kind == 'api':
            literal = m.packet['api_literal']
            value = dict(profile=literal['profile'], module=literal['module'], domains={key: item
                for key, item in literal['full_domains'].items() if not spec['selected'] or key in literal['selected_run_domain_keys']},
                functions={key: item for key, item in literal['functions'].items() if not spec['selected'] or key == 'run'})
            expected = dict(value, fingerprint=hashlib.sha256(canonical(value).encode()).hexdigest())
            same(decode(text), expected, 'full/selected Source API differs')
        elif kind == 'emit':
            same(text, '', 'file emission wrote stdout')
            product, mapping = str(unit['core']), str(unit['directory'] / 'map.json')
            expected_files.update((product, mapping))
            mapped = decode(files[mapping])
            need(mapped['source'] == unit['source']['path'].name and mapped['mappings'], 'wrong/missing retained authored map')
        elif kind == 'snapshot':
            path = spec['path']
            if spec.get('project'):
                projected, changes = h.rt.project_imports(files[str(unit['core'])], str(unit['core']), path,
                                                         str(unit['provider']), str(group['script']['path']))
                same(files[path], projected, 'Reference projection changed non-import bytes')
                same(len(changes), 1, 'projection changed multiple imports')
                projections.append(dict(unit=unit['id'], control=group['script']['id'], changes=changes))
                expected_files.add(path)
            value = decode(text)
            expected = dict(version=1, entry=path, sources=h.rt.checked_sources(path, data['files']),
                            interface=interface(None if spec['subject'] == 'provider' else unit['style']))
            same(value, expected, 'full snapshot/ordered closure/val/private Reader differs')
        elif kind == 'Reference':
            actual = [decode(line) for line in text.splitlines()]
            same(actual, [h.codec.reference_literal(row, 'result') for row in group['rows']], 'Reference result/Trap/Fault differs from literals')
            observations += [dict(backend='Reference', unit=unit['id'], history=row['id'], actual=value)
                             for row, value in zip(group['rows'], actual)]
        elif kind == 'export':
            h.codec.check_c_abi(text, 1)
            path = str(unit['directory'] / 'generated.c')
            same(files[path], text, 'physical C export differs from actual stdout')
            expected_files.add(path)
        elif kind == 'build':
            same(text, '', 'C compiler wrote stdout')
        elif kind == 'native':
            row = next(row for row in unit['rows'] if row['id'] == spec['history'])
            actual = decode(text)
            same(actual, h.codec.native_literal(row, 'result'), 'full REPORT/result/sentinels/events/custody/FILE/token differs')
            view = deepcopy(actual)
            view['words'] = actual['words'][:2] if actual['ok'] else []
            view['outputs_before'], view['outputs_after'] = actual['outputs_before'][:2], actual['outputs_after'][:2]
            observations.append(dict(backend='native', unit=unit['id'], history=row['id'], mode=spec['mode'],
                                     actual_raw=actual, actual_Result=view))
            if spec['retire']:
                retirements.append((spec['binary'], spec['label']))
        else:
            raise ValueError('unimplemented expected actor kind')
    same(set(files), expected_files, 'missing/extra retained materialization/product')
    same(data['raw_leaf_projections'], m.raw_leaves, 'raw-only reversible provider transformation ledger differs')
    same(data['projections'], projections, 'missing/changed102 import-only projections')
    same(data['grant_refusals'], grants, 'missing/changed108 actual grant refusals')
    same(data['observations'], observations, 'observations omitted/relabelled/filled from other outputs')
    same([sum(row['backend'] == kind for row in observations) for kind in ('Reference', 'native')], [114, 342], 'wrong observation coverage')
    same(len(data['cleanup']), 108, 'missing output retirements')
    same(len(retirements), 108, 'wrong reconstructed final-consumer inventory')
    for expected, row in zip(retirements, data['cleanup']):
        same(set(row), {'path', 'after', 'removed', 'absent', 'consumers', 'bytes', 'allocated_bytes', 'process_inspections'},
             'retirement record shape changed')
        same([row[k] for k in ('path', 'after', 'removed', 'absent', 'consumers')],
             [*expected, True, True, []], 'retirement omitted/wrong final joined consumer')
        need(type(row['bytes']) is int and row['bytes'] > 0 and type(row['allocated_bytes']) is int and row['allocated_bytes'] > 0,
             'missing actual retirement sizes')
        need(type(row['process_inspections']) is list and all(set(p) == {'pid', 'identity', 'matched'} and
             type(p['pid']) is int and p['pid'] > 0 and
             p['identity'] == 'cmdline-fallback' and p['matched'] is False for p in row['process_inspections']), 'bad consumer inspection record')
        binary = artifacts / row['path'].removeprefix('$RUN_ROOT/')
        need(not binary.exists() and not binary.is_symlink(), 'retired binary remains in retained tree')
    same(data['recovered_bytes'], sum(row['bytes'] for row in data['cleanup']), 'logical reclaimed total differs')
    same(data['recovered_allocated_bytes'], sum(row['allocated_bytes'] for row in data['cleanup']), 'allocated reclaimed total differs')
    protected = [row['protected'] for row in data['guards']]
    need(all(type(n) is int and n >= 0 for n in protected) and protected == sorted(protected) and protected[0] == 0,
         'malformed/nonmonotone source/artifact guards')
    same(protected[-1], len(files) + len({path for _, path in bindings}) + 3, 'incomplete final protected inventory')
    for retry in data['retirement_inspection_retries']:
        need((retry['path'], retry['after']) in retirements and type(retry['attempt']) is int and 1 <= retry['attempt'] <= 3 and
             retry['wait_ms'] == 25 and retry['reason'].startswith('cannot inspect same-UID process identity before output retirement: '),
             'unrecognized retirement retry/failure hidden')
    prerequisites(receipts, data, origin, norm)
    return dict(status='passed-offline-focused-edited-runtime-receipt', producing_revision=PRODUCER, mode=mode,
        actors=1064, snapshots=153, paired_histories=19, Reference=114, native=342, exports=36,
        grant_refusals=108, builds=108, retired=108, retained_files=len(files),
        limits='Saved finite informed/reused receipts only; no replay, source/executable seal, static parity, '
               'editor/facts authority, native theorem or whole-agent/cost claim.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--origin-root', type=Path, required=True)
    parser.add_argument('--mode', choices=('normal', 'optimized'), required=True)
    args = parser.parse_args()
    print(json.dumps(audit(args.artifacts.absolute(), args.origin_root.absolute(), args.mode), sort_keys=True))


if __name__ == '__main__':
    main()
