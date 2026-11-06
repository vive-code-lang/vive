#!/usr/bin/env python3
"""Read the saved primary39 R2 receipt. Git/file reads only; never launch actors."""
import argparse
import ast
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import stat
import subprocess
import sys
from types import ModuleType, SimpleNamespace

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'AGENTS.md').is_file() and (p / '.git').exists())
SOURCE = '43280c3cd7f2365d56f9e556325044cfa90bf0c2'
CORE = 'b9856e35ba97a1109aade6c564c20d1576bc0a89'
PACKET = 'surface/tests/resources/count-iteration/scopes/'
POSITIVE = 'surface/authoring/count-resource/runtime.py'
OLD = 'surface/tests/resources/count-iteration/'
_GIT = {}; _MODULES = {}


def require(value, message):
    if not value: raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def same(actual, expected, message):
    if isinstance(actual, set) and isinstance(expected, set):
        actual, expected = sorted(actual), sorted(expected)
    require(canonical(actual) == canonical(expected), message)


def decode(text):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, 'duplicate JSON key'); result[key] = value
        return result
    def bad(value): raise ValueError('unexpected JSON number ' + value)
    return json.loads(text, object_pairs_hook=pairs, parse_float=bad, parse_constant=bad)


def git(*args):
    require(args[0] in ('show', 'rev-parse', 'diff'), 'auditor permits only source Git reads')
    if args not in _GIT:
        p = subprocess.run(['git', *args], cwd=ROOT, capture_output=True, text=True, timeout=30)
        require(p.returncode == 0 and not p.stderr, 'Git source read failed')
        _GIT[args] = p.stdout
    return _GIT[args]


def frozen(revision, path): return git('show', revision + ':' + path)


def pinned(path, revision=SOURCE):
    """Only fixed pure-check modules; no producer main/setup or compiler is called."""
    key = (revision, path)
    if key not in _MODULES:
        m = ModuleType('_r2_saved_' + str(len(_MODULES)))
        m.__file__ = str(ROOT / path); sys.modules[m.__name__] = m
        exec(frozen(revision, path), m.__dict__)
        _MODULES[key] = m
    return _MODULES[key]


def function(path, name, namespace, revision=SOURCE):
    node = next(n for n in ast.parse(frozen(revision, path)).body if isinstance(n, ast.FunctionDef) and n.name == name)
    exec(compile(ast.Module(body=[node], type_ignores=[]), str(ROOT / path), 'exec'), namespace)
    return namespace[name]


def helpers():
    codec = pinned(PACKET + 'runtime_codecs.py'); plan = pinned(PACKET + 'runtime_plan.py')
    admission = pinned(PACKET + 'admission.py'); rt = pinned(OLD + 'runtime.py')
    latch = pinned('surface/tests/count-iteration/latch/runtime.py')
    return SimpleNamespace(codec=codec, plan=plan, admission=admission, rt=rt, latch=latch)


def model(data, h):
    """Reconstruct cases, artifacts and1358 intended argv from immutable sources."""
    a = h.admission; c = h.codec; out = Path('$RUN_ROOT'); root = Path('$VIVE_ROOT')
    original = frozen(a.FREEZE, PACKET + 'matrix.json'); additions = frozen(a.ADDITIONS, PACKET + 'additions/matrix.json')
    rows = c.rows(decode(original), decode(additions)); files = {
        str(out / 'inputs/original34.json'): original, str(out / 'inputs/additive5.json'): additions}
    reader = frozen(a.READER, a.READER_PATH); lease = frozen(a.PROVIDERS, PACKET + 'providers/lease.vive')
    providers = {kind: out / 'providers' / (kind + '.vive') for kind in ('reader', 'lease')}
    for kind, text in [('reader', reader), ('lease', lease)]: files[str(providers[kind])] = text
    negative = pinned('surface/authoring/count-resource/negative/audit.py')
    namespace = dict(require=require, rt=SimpleNamespace(same=same))
    projection = function(POSITIVE, 'raw_leaf_projection', namespace)
    scripts = {}
    for row in rows:
        key = row['provider_kind'] + ':' + c.canonical(row['provider'])
        if key not in scripts:
            kind = row['provider_kind']; ident = 'script-' + str(len(scripts)).zfill(2)
            source = reader if kind == 'reader' else lease
            text, _ = negative.scripted_provider(source, row['provider'])
            script = dict(id=ident, kind=kind, controls=row['provider'], path=out / 'scripted' / ident / 'provider.vive')
            # Projection uses only the qualified raw declaration signatures.
            reference = pinned(OLD + 'reference.py', '5d082c9142a4f1dfafbf8233c9741bfcb844e050')
            script['changes'] = projection(source, text, reference)
            scripts[key] = script; files[str(script['path'])] = text
    sources = []; units = []
    for policy in ('keep', 'replace'):
        for template, entries in a.MODULES.items():
            revision = a.ADDITIONS if template.startswith('additions/') else a.FREEZE
            text = a.expand(frozen(revision, PACKET + template), policy)
            ident = template.removesuffix('.vive.in').replace('/', '-') + '-' + policy
            source = dict(id=ident, path=out / 'sources' / (ident + '.vive'), text=text, template=template,
                policy=policy, provider='lease' if template == 'lease.vive.in' else 'reader', api=a.public_api(text, entries))
            sources.append(source); files[str(source['path'])] = text
            for entry in entries:
                selected = [r for r in rows if r['template'] == template and r['entry'] == entry]
                for style in ('inline', 'shared'):
                    name = ident + '-' + entry + '-' + style; directory = out / 'units' / name; groups = []
                    for key, script in scripts.items():
                        part = [r for r in selected if r['provider_kind'] + ':' + c.canonical(r['provider']) == key]
                        if part: groups.append(dict(script=script, rows=part, path=out / 'reference' / name / script['id'] / 'client.vive'))
                    units.append(dict(id=name, directory=directory, core=directory / 'generated.vive', source=source,
                        entry=entry, style=style, arity=len(source['api']['functions'][entry]['parameters']), rows=selected, groups=groups))
    r = SimpleNamespace(root=root, out=out, codec=c, sources=sources, scripts=scripts, units=units,
        providers=providers, tools=data['tools'], transport=out / 'transport/result.c',
        observer=out / 'observer-tree/surface/authoring/count-resource/observer.c')
    r.plan, r.counts = h.plan.build(r, h.latch)
    for path in ('surface/authoring/count-resource/observer.c', OLD + 'observer.c'):
        files[str(out / 'observer-tree' / path)] = frozen('5d082c9142a4f1dfafbf8233c9741bfcb844e050', path)
    files[str(r.transport)] = frozen(a.CORE_DELTA_REVIEW, PACKET + 'transport/result.c')
    files[str(out / 'reviewed-Core-delta.patch')] = git('diff', CORE, SOURCE, '--', 'core')
    r.expected_files = files
    return r


def header(data):
    same([data.get(k) for k in ('format', 'status', 'source_revision', 'core_tools_built_from', 'actual_core_tools_built_from')],
        ['count-scope-primary-runtime-1', 'passed-primary39-count-scope-Source-Reference-native', SOURCE, CORE, CORE],
        'receipt is live/failed or has different producing Source/Core tools')
    require(data.get('first_failure') is None and data.get('failures') == [] and data.get('remaining_outputs') == [],
            'receipt retains failure or native output')
    same([data.get(k) for k in ('original_histories', 'original_Reader', 'original_Lease', 'additive_histories')], [34,31,3,5],
         'changed original/additive independent history classification')
    same(data.get('phase'), 'R2-primary-runtime', 'wrong qualification phase')


def physical_files(data, artifacts, origin):
    """Compare every retained physical artifact with its recorded normalized bytes."""
    require(artifacts.resolve() == artifacts and artifacts.is_dir(), 'canonical artifact directory required')
    old_out = origin / data['artifacts_relative']; captured = {}
    require(old_out.is_relative_to(origin / '.local') and '..' not in old_out.parts, 'invalid original run basis')
    def norm(text): return text.replace(str(old_out), '$RUN_ROOT').replace(str(origin), '$VIVE_ROOT')
    for row in data['files']:
        key = row['path']; require(key.startswith('$RUN_ROOT/') and key not in captured, 'unsafe/duplicate artifact path')
        same(row['mode'], '0644', 'wrong artifact mode record')
        relative = Path(key.removeprefix('$RUN_ROOT/'))
        require('..' not in relative.parts, 'artifact traversal')
        path = artifacts / relative; info = path.lstat()
        require(path.resolve() == path and stat.S_ISREG(info.st_mode) and stat.S_IMODE(info.st_mode) == 0o644,
                'artifact redirected or wrong kind/mode')
        text = path.read_text(); same(norm(text), row['text'], 'retained artifact bytes differ')
        captured[key] = text
    actual = set()
    for path in artifacts.rglob('*'):
        require(path.resolve() == path and not path.is_symlink(), 'redirected artifact tree member')
        if path.is_file(): actual.add('$RUN_ROOT/' + path.relative_to(artifacts).as_posix())
    same(actual, set(captured) | {'$RUN_ROOT/report.json'}, 'unretained/missing artifact tree member')
    return captured


def audit(data, captured, origin=ROOT):
    header(data); h = helpers(); r = model(data, h); c = h.codec
    same(data['planned_actors'], r.plan, 'saved actor plan changed')
    require(len(data['commands']) == len(r.plan) == 1358 and
        data['validated_stages'] == [s['label'] for s in r.plan], 'missing/unvalidated actor')
    same([g['phase'] for g in data['guards']], ['initial'] +
        [phase + ':' + spec['label'] for spec in r.plan for phase in ('before', 'after')] + ['final'],
        'missing/reordered Source/tool guards')
    require(all(type(g['protected']) is int and g['protected'] >= 0 for g in data['guards']) and
        data['guards'][0]['protected'] == 0, 'malformed protected-source guard')
    same(data['environment'], h.latch.ENV, 'fatal sanitizer environment changed')
    same(set(data['tools']), {'python','lake','cc'}, 'tool role inventory changed')
    expected_tools = set(data['tools'].values()) | {
        '$VIVE_ROOT/core/.lake/build/bin/' + name for name in ('vive', 'declarations', 'nativeC')}
    same(set(data['tool_files']), expected_tools, 'recorded tool identity inventory changed')
    require(all(len(facts) == 5 and all(type(n) is int for n in facts) and
        facts[2] > 0 and facts[3] > 0 and facts[4] & 0o111 for facts in data['tool_files'].values()),
        'missing historical tool identities')
    for command in data['git_commands']:
        require(command['outcome'] == 'completed' and type(command['returncode']) is int and
            command['returncode'] == 0 and not command['stderr'] and command['argv'][0] == 'git' and
            command['argv'][1] in ('show', 'rev-parse', 'status', 'diff'), 'failed/non-read-only Git provenance')
        if command['argv'][1:] == ['rev-parse', 'HEAD']:
            same(command['stdout'], SOURCE + '\n', 'producer HEAD drifted')
        if command['argv'][1] == 'status':
            require(command['stdout'] == '', 'producer recorded dirty guarded source')
    require(sum(command['argv'][1:] == ['rev-parse','HEAD'] for command in data['git_commands']) == len(data['guards']),
        'Source guard Git observations missing')
    by_file = {f['path']: f['text'] for f in data['files']}
    require(len(by_file) == len(data['files']), 'duplicate artifact record')
    for path, text in r.expected_files.items(): same(by_file[path], text, 'frozen Source/provider/raw tape artifact changed')
    require(set(data['source_objects']) == {'core','surface/compiler','surface/tools','surface/vive'}, 'missing producing Source objects')
    helper_paths = [PACKET + n for n in ('runtime.py','runtime_codecs.py','runtime_plan.py','runtime_prerequisites.py','admission.py')]
    helper_paths += ['surface/tests/count-iteration/latch/runtime.py',POSITIVE,OLD+'runtime.py',
        'surface/tests/cross_layer/processes.py','surface/tests/results/Reference.lean',
        PACKET+'qualify_lease_adapter.py',PACKET+'transport/check.py']
    same(data['helper_inventory'], helper_paths, 'helper Git inventory incomplete')
    adapter = '5d082c9142a4f1dfafbf8233c9741bfcb844e050'; adir = 'surface/authoring/count-resource/'
    reader_inputs = [adir+n for n in ('adapters.py','observer.c','adapter-probe.c','adapter-probe.vive.inc',
        'adapter-cases.json','adapter-fault-mapping.json','qualify_adapters.py')]
    reader_inputs += [OLD+n for n in ('reference.py','observer.c','preserved/provider.vive')]
    reader_inputs += ['surface/tests/results/Reference.lean','surface/tests/cross_layer/processes.py']
    bindings = [(SOURCE,p) for p in helper_paths] + [(h.admission.FREEZE,PACKET+'matrix.json'),
        (h.admission.ADDITIONS,PACKET+'additions/matrix.json'),(h.admission.READER,h.admission.READER_PATH),
        (h.admission.PROVIDERS,PACKET+'providers/lease.vive')]
    bindings += [(adapter,p) for p in [adir+'adapters.py',OLD+'reference.py',*reader_inputs,
        adir+'adapter-cases.json',adir+'adapter-fault-mapping.json',adir+'adapter-probe.vive.inc']]
    bindings += [(h.admission.CORE_DELTA_REVIEW,PACKET+'transport/'+p) for p in ('result.c','driver.c','check.py','result.c')]
    bindings += [(adapter,p) for p in (adir+'observer.c',OLD+'observer.c')]
    bindings += [(h.admission.ADDITIONS if p.startswith('additions/') else h.admission.FREEZE,PACKET+p)
        for _ in ('keep','replace') for p in h.admission.MODULES]
    same(sorted((i['revision'],i['path']) for i in data['source_inputs']), sorted(bindings), 'source input inventory changed')
    for item in data['source_inputs']:
        same(item['blob'], git('rev-parse', item['revision'] + ':' + item['path']).strip(), 'source blob provenance changed')
        expected = frozen(item['revision'], item['path']).replace(str(origin), '$VIVE_ROOT')
        same(item['text'], expected, 'source input differs from its exact Git object')
    for path, identity in data['source_objects'].items():
        same(identity, git('rev-parse', SOURCE + ':' + path).strip(), 'producing Source object changed')
    same(data['fixture_revision'], h.admission.FREEZE, 'different original semantic pin')
    protected = [g['protected'] for g in data['guards']]
    require(protected == sorted(protected) and protected[-1] == len(set(i['path'] for i in data['source_inputs'])) + len(by_file),
        'protected Source/artifact count changed')
    same(data['reviewed_core_delta']['revision'], SOURCE, 'different Core source review pin')
    same(data['reviewed_core_delta']['paths'], h.admission.CORE_DELTA_PATHS, 'different Core docs/test delta')
    lease = pinned(PACKET+'qualify_lease_adapter.py')
    renamed, alpha = lease.rename_provider(r.expected_files[str(r.providers['reader'])])
    same(renamed, r.expected_files[str(r.providers['lease'])], 'provider alpha declaration changed')
    same(data['Lease_provider_alpha'], alpha, 'provider alpha ledger changed')
    same(data['raw_leaf_projections'], [dict(id=s['id'],provider=s['kind'],controls=s['controls'],changes=s['changes'])
        for s in r.scripts.values()], 'raw leaf reversible projection ledger changed')
    expected_observations = []; projections = []; guards = []; grants = []; apis = []; binaries = []
    interfaces = {}; expected_paths = set(r.expected_files)
    expected_paths.update('$RUN_ROOT/prerequisites/' + name for name in (
        'actual-Core-build.json', 'Reader-raw-qualified.json', 'Lease-raw-qualified.json', 'typed-transport-qualified.json'))
    for spec, command in zip(r.plan, data['commands']):
        same({k:command[k] for k in ('label','kind','argv','cwd')},
            {k:spec[k] for k in ('label','kind','argv')} | {'cwd':spec.get('cwd','$VIVE_ROOT')}, 'actor identity/cwd changed')
        same(command['launcher_argv'], [r.tools['python'], '$VIVE_ROOT/' + POSITIVE, '--_exec', *spec['argv']], 'launcher changed')
        same(command['timeout'], 300 if spec['kind'] in ('build','Reference') else 180, 'actor timeout changed')
        require(command['outcome'] == 'completed' and type(command['returncode']) is int and
            command['returncode'] == (1 if spec['kind'] == 'grant-denial' else 0), 'actor process outcome changed')
        kind = spec['kind']; unit = next((u for u in r.units if u['id'] == spec.get('unit')), None)
        group = next((g for g in unit['groups'] if g['script']['id'] == spec.get('group')), None) if unit else None
        source = unit['source'] if unit else next((s for s in r.sources if s['id'] == spec.get('source')), None)
        text = command['stdout']
        if kind == 'grant-denial':
            require(not text and 'requires host trust for declaring module ' + repr(str(r.providers[source['provider']]))
                in command['stderr'], 'wrong provider/grant refusal')
            grants.append(dict(unit=unit['id'], category=spec['category'])); continue
        require(command['stderr'] == '', 'unexpected successful actor diagnostic')
        if kind == 'Source-check':
            value = decode(text); same([value[k] for k in ('status','profile','core_admission')], ['checked','scalar-0','not-run'], 'wrong Source check')
        elif kind == 'api':
            value = decode(text); expected = deepcopy(source['api'])
            expected['fingerprint'] = hashlib.sha256(canonical(expected).encode()).hexdigest()
            same(value, expected, 'frozen public Source contract changed'); apis.append(dict(source=source['id'], actual=value))
        elif kind == 'emit':
            require(not text, 'file emission wrote stdout')
            core = str(unit['core']); mapped = str(unit['directory'] / 'source-map.json')
            expected_paths.update((core, mapped)); mapping = decode(by_file[mapped])
            require(mapping['source'] == source['path'].name, 'Source map names wrong file')
            needs_read = (source['template'],unit['entry']) in {('reader.vive.in','run'),('worker.vive.in','via_worker'),
                ('lease.vive.in','run'),('additions/assignment.vive.in','assign'),('additions/endpoint-guard.vive.in','endpoint'),
                ('additions/captured-local.vive.in','capture')}
            guards.append(dict(unit=unit['id'], actual=c.payload_guards(by_file[core], mapping, needs_read, source['text'])))
        elif kind == 'admit': require(text.startswith('checked '), 'actual Core admission missing')
        elif kind == 'snapshot':
            if spec.get('project'):
                path = str(group['path']); projected, changes = h.rt.project_imports(by_file[str(unit['core'])],
                    str(unit['core']), path, str(r.providers[source['provider']]), str(group['script']['path']))
                same(by_file[path], projected, 'projection changed non-import Source-product bytes')
                require(len(changes) == 1, 'projection changed multiple imports'); expected_paths.add(path)
                projections.append(dict(unit=unit['id'], group=group['script']['id'], changes=changes,
                    original=str(unit['core']), projected=path, fresh_Source_product=True))
            value = decode(text); path = spec['path']
            same([value[k] for k in ('entry','version','sources')], [path,1,h.rt.checked_sources(path,data['files'])], 'snapshot closure changed')
            if spec['subject'] in ('provider','script'):
                c.provider_abi(value['interface'], spec['provider'])
                key = spec['provider']
                if key in interfaces: same(value['interface'], interfaces[key], 'provider/script interface changed')
                else: interfaces[key] = value['interface']
            else:
                c.check_core_abi(value['interface'], unit['arity']); key = unit['id']
                entry = next(p for p in value['interface']['procedures'] if p['name'] == 'surface_export')
                for index, formal in enumerate(entry['formals']):
                    if unit['style'] == 'inline' and index < unit['arity']:
                        require(formal.get('valueInput') is True, 'Source value-input marker changed')
                    else:
                        require('valueInput' not in formal or formal['valueInput'] is False,
                                'Source value-input marker changed')
                if spec['subject'] == 'projection': same(value['interface'], interfaces[key], 'import-only ABI changed')
                else: interfaces[key] = value['interface']
        elif kind == 'Reference':
            actual = [decode(line) for line in text.splitlines()]
            same(actual, [c.reference_literal(row,source['policy']) for row in group['rows']], 'Reference error/policy/Fault changed')
            expected_observations.extend(dict(backend='Reference',unit=unit['id'],cohort=row['cohort'],provider=row['provider_kind'],
                case=row['id'],actual=value) for row,value in zip(group['rows'],actual))
        elif kind == 'export':
            c.check_c_abi(text, unit['arity']); path = str(unit['directory'] / 'generated.c')
            same(by_file[path], text, 'captured actual C export differs'); expected_paths.add(path)
        elif kind == 'build': require(not text, 'C compiler wrote stdout'); binaries.append(spec['binary'])
        elif kind == 'native':
            row = next(x for x in unit['rows'] if x['id'] == spec['case']); raw = decode(text)
            view = c.check_native(raw,row,source['policy'])
            expected_observations.append(dict(backend='native',unit=unit['id'],mode=spec['mode'],cohort=row['cohort'],
                provider=row['provider_kind'],case=row['id'],actual_raw=raw,actual_Result=view))
        elif kind == 'version': require(bool(text.strip()), 'tool version absent')
    same(data['observations'], expected_observations, 'observations omitted/relabelled/filled from expectations')
    same(data['projections'], projections, 'projection ledger changed'); same(data['payload_products'],guards,'payload guard ledger changed')
    same(data['grant_refusals'],grants,'grant refusals omitted'); same(data['APIs'],apis,'API ledger changed')
    same(set(by_file), expected_paths, 'missing/unexpected retained artifact')
    retire_labels = [s['label'] for s in r.plan if s['kind'] == 'native' and s['retire']]
    require(len(data['cleanup']) == 144 and [c['path'] for c in data['cleanup']] == binaries and
        [c['after'] for c in data['cleanup']] == retire_labels and
        all(c['removed'] is True and c['absent'] is True and c['consumers'] == [] and
            type(c['bytes']) is int and c['bytes'] > 0 and type(c['allocated_bytes']) is int and c['allocated_bytes'] > 0
            for c in data['cleanup']), 'retirement missing/unsafe')
    for retired in data['cleanup']:
        require(type(retired['process_inspections']) is list and all(type(p['pid']) is int and p['pid'] > 0 and
            p['identity'] == 'cmdline-fallback' and p['matched'] is False for p in retired['process_inspections']),
            'retirement process inspection malformed')
    same(data['recovered_bytes'],sum(c['bytes'] for c in data['cleanup']),'logical retirement total changed')
    same(data['recovered_allocated_bytes'],sum(c['allocated_bytes'] for c in data['cleanup']),'allocated retirement total changed')
    expected_coverage = dict(commands=1358,actor_counts=r.counts,original_Reader=31,original_Lease=3,additive=5,
        Reference=156,native=468,exports=48,C_builds=144,retirements=144,grant_refusals=144)
    same(data['coverage'],expected_coverage,'coverage changed')
    validate_prerequisites(captured, origin, h)
    return dict(status='passed-pure-saved-R2-primary-receipt-audit', source_revision=SOURCE, actual_Core_build=CORE,
                actors=1358, histories=39, Reference=156, native=468, artifacts=len(by_file))


def validate_prerequisites(captured, origin, h):
    a = h.admission
    def receipt(name): return decode(captured['$RUN_ROOT/prerequisites/' + name])
    a.build_provenance(receipt('actual-Core-build.json'))
    pre = pinned(PACKET + 'runtime_prerequisites.py'); lease = pinned(PACKET + 'qualify_lease_adapter.py'); lease.ROOT = origin
    ref = pinned(OLD + 'reference.py', '5d082c9142a4f1dfafbf8233c9741bfcb844e050')
    namespace = dict(require=require, rt=h.rt, ROOT=origin, Path=Path, deepcopy=deepcopy, OLD=OLD, HERE='surface/authoring/count-resource/',
        PROVIDER=a.READER_PATH, PROFILE='cost-close-payload-v1', MODES=h.latch.MODES)
    raw = function(POSITIVE,'raw_leaf_projection',namespace)
    validate_reader = function(POSITIVE,'validate_adapter_receipt',namespace)
    positive = SimpleNamespace(rt=h.rt,validate_adapter_receipt=validate_reader,raw_leaf_projection=raw)
    adapter_namespace = dict(_legacy=ref)
    transform = function('surface/authoring/count-resource/adapters.py','transform_provider',adapter_namespace,
        '5d082c9142a4f1dfafbf8233c9741bfcb844e050')
    adapter = SimpleNamespace(_legacy=ref,transform_provider=transform)
    raw_reader = receipt('Reader-raw-qualified.json'); pre.reader(raw_reader,positive,adapter,origin)
    for path,text in raw_reader['inputs'].items(): same(text,frozen(pre.READER_GATE,path),'Reader prerequisite input changed')
    directory = 'surface/authoring/count-resource/'
    cases = decode(frozen(pre.READER_GATE,directory+'adapter-cases.json'))['cases']
    mapping = decode(frozen(pre.READER_GATE,directory+'adapter-fault-mapping.json'))
    probe = frozen(pre.READER_GATE,directory+'adapter-probe.vive.inc')
    pre.lease(receipt('Lease-raw-qualified.json'),lease,h.latch,adapter,positive,cases,mapping,probe,
        frozen(a.PROVIDERS,PACKET+'providers/lease.vive'),origin)
    constants = {}
    for node in ast.parse(frozen(pre.TRANSPORT_GATE,PACKET+'transport/check.py')).body:
        if (isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and
                node.targets[0].id in ('MODES','INPUTS','OUTPUTS')):
            constants[node.targets[0].id] = ast.literal_eval(node.value)
    pre.transport(receipt('typed-transport-qualified.json'),SimpleNamespace(**constants),origin)


def read_receipt(report, artifacts, origin):
    require(report.resolve() == report and report == artifacts / 'report.json', 'report must be the retained canonical receipt')
    require(stat.S_ISREG(report.lstat().st_mode), 'receipt is not a regular file')
    data=decode(report.read_text());header(data)
    return data,physical_files(data,artifacts,origin)


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--report',required=True,type=Path)
    p.add_argument('--artifacts',required=True,type=Path);p.add_argument('--origin-root',type=Path,default=ROOT)
    args=p.parse_args(argv)
    data,captured=read_receipt(args.report.absolute(),args.artifacts.absolute(),args.origin_root.absolute())
    print(json.dumps(audit(data,captured,args.origin_root.absolute()),sort_keys=True))


if __name__=='__main__':main()
