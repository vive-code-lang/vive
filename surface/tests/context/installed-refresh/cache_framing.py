"""Qualify the approved compiler checkout cache and complete A04 framing."""
import argparse
import base64
import hashlib
import importlib.util
import json
from pathlib import Path
import py_compile
import re
import stat
import subprocess
import sys
import types

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'AGENTS.md').is_file() and (p/'surface/vive').is_file())
HERE = 'surface/tests/context/installed-refresh/'
PUBLIC = HERE+'cache_framing.py'
PRODUCER = '9d512f819433c0e798ecc391c69c4c21acd275db'
APPROVAL = '63601a853ed65ed45521d780369a0ae8f788be77'
CONTRACT = 'a36bd7337cf504500730355e71ad0d234a2e6f88'
BASELINE = 'eff28c08313aff05e133bcaa17e673047f3c84f8'
READER = 'e53031890cf3d1091eb92e395b5bd0a898a0a84b'
COMPILER_A = '80f26bfb8033e367f12ff4247b03d3bd09d3458b'
BRIDGE = 'surface/tests/context/captured-bridge/'
SOURCE_A = b"STAMP = 'ordinary-A'\n"
SOURCE_B = b"STAMP = 'ordinary-B'\n"


def require(value, message):
    if not value: raise RuntimeError(message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode()


def same(actual, expected, message):
    if type(actual) is bytes or type(expected) is bytes:
        require(type(actual) is bytes and type(expected) is bytes and actual == expected, message)
    else: require(canonical(actual) == canonical(expected), message)


def decode(raw):
    def pairs(rows):
        value = {}
        for key, item in rows:
            require(key not in value, 'duplicate JSON key'); value[key] = item
        return value
    def refuse(_): raise RuntimeError('outside finite all-integer JSON profile')
    return json.loads(raw.decode(), object_pairs_hook=pairs, parse_float=refuse, parse_constant=refuse)


def write(path, value):
    path.write_bytes(json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False).encode()+b'\n')


def regular(path):
    info = path.lstat()
    require(path.resolve(strict=True) == path and stat.S_ISREG(info.st_mode), 'redirected/nonregular input')
    return [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, stat.S_IMODE(info.st_mode)]


def main():
    parser = argparse.ArgumentParser(description=__doc__); parser.add_argument('--source-revision', required=True)
    for name in ('artifact', 'build-record', 'output'): parser.add_argument('--'+name, required=True, type=Path)
    args = parser.parse_args(); out = args.output.absolute()
    require(Path(__file__).resolve() == ROOT/PUBLIC, 'promote and commit reviewed receiver first')
    require(re.fullmatch('[0-9a-f]{40}', args.source_revision) is not None and sys.flags.optimize in (0, 1), 'full producing pin and optimize0/1 required')
    require(out.resolve() == out and out.is_relative_to(ROOT/'.local') and out != ROOT/'.local' and not out.exists(), 'fresh canonical ignored output required')
    out.mkdir(mode=0o700); watched = {}; current = 'setup'
    report = dict(status='running', source_revision=args.source_revision, producer_revision=PRODUCER, approval_revision=APPROVAL,
        contract_revision=CONTRACT, old_installation_revision=BASELINE, reader_revision=READER, python_optimize=sys.flags.optimize,
        argv=sys.argv, helpers=[], actors=[], first_failure=None,
        plan=['ordinary-cache-B', 'installed-A-A11', 'installed-B-A11', 'framing-short-A04', 'framing-long-A04'],
        limits='PYC01 and actual complete-reply framing only. No primary33/FIFO/member faults/build/provider operations/client runtime, new public authority, global deadline or token/native theorem.')
    def save(): write(out/'report.json', report)
    def git(*words):
        process = subprocess.run(['git', *words], cwd=ROOT, capture_output=True, timeout=60, check=True)
        require(not process.stderr, 'Git source read diagnostics'); return process.stdout
    def guard():
        same(git('rev-parse', 'HEAD').decode().strip(), args.source_revision, 'HEAD changed')
        require(not git('status', '--porcelain', '--untracked-files=normal'), 'dirty producing checkout')
        for path, (raw, identity) in watched.items():
            same(regular(path), identity, 'bound input identity changed'); same(path.read_bytes(), raw, 'bound bytes changed')
    def retain(path, raw):
        require(not path.exists(), 'refuse evidence overwrite'); path.parent.mkdir(parents=True, exist_ok=True); path.write_bytes(raw)
        watched[path] = (raw, regular(path)); return path
    def watch(path): watched[path] = (path.read_bytes(), regular(path))
    def source(pin, path):
        raw = git('show', pin+':'+path); retain(out/'used-source'/pin/path, raw)
        report['helpers'].append(dict(git=pin, path=path, blob=blob(raw), bytes=len(raw))); return raw
    def load(name, pin, path):
        require(name not in sys.modules, 'helper already loaded'); module = types.ModuleType(name); module.__file__ = str(ROOT/path); sys.modules[name] = module
        exec(compile(source(pin, path), 'git:'+pin+':'+path, 'exec', dont_inherit=True, optimize=sys.flags.optimize), module.__dict__); return module
    save()
    try:
        guard(); source(args.source_revision, PUBLIC)
        recipe = load('_cache_framing_recipe', PRODUCER, HERE+'installation.py')
        same([recipe.APPROVAL_GIT, recipe.APPROVAL_PATH], [APPROVAL, HERE+'approval.json'], 'wrong independent approval')
        # eff28 supplies the immutable old producer. Full integrity.py was added
        # later; use the same separately frozen e530 reader as primary/IO.
        names = ('installation', 'integrity', 'check'); absent = object(); previous = {n: sys.modules.get(n, absent) for n in names}
        try:
            for name in names: sys.modules.pop(name, None)
            old_recipe = load('installation', BASELINE, BRIDGE+'installation.py')
            integrity = load('integrity', READER, BRIDGE+'integrity.py'); reader = load('check', READER, BRIDGE+'check.py')
        finally:
            for name, value in previous.items():
                if value is absent: sys.modules.pop(name, None)
                else: sys.modules[name] = value
        processes = load('_cache_framing_processes', args.source_revision, 'surface/tests/cross_layer/processes.py')
        packet_raw = git('show', CONTRACT+':'+HERE+'cases.json'); retain(out/'cases.json', packet_raw); packet = decode(packet_raw); inputs = packet['literal_inputs']
        oracles = {}
        for name, key in [('source', 'source_oracle'), ('bridge', 'bridge_oracle')]:
            row = inputs[key]; raw = git('show', row['git']+':'+row['path']); same(blob(raw), row['blob'], 'wrong frozen oracle'); retain(out/(name+'-oracle.json'), raw); oracles[name] = decode(raw)
        oracle, bridge = oracles['source'], oracles['bridge']; states = {s['id']: s for s in bridge['source_oracle']['expected_states']}
        same(len(oracle['fixtures']['client.vive']), 53, 'not original Source53'); client = ('\n'.join(oracle['fixtures']['client.vive'])+'\n').encode()
        provider_row = inputs['ordinary']; raw = git('show', inputs['providers_git']+':'+provider_row['path']); same(blob(raw), provider_row['blob'], 'actual provider differs')
        provider = retain(out/'provider.vive', raw)
        artifact, record = args.artifact.absolute(), args.build_record.absolute(); a = inputs['artifact']
        for path, expected, size in [(artifact, a['blob'], a['bytes']), (record, a['build_record_blob'], None)]:
            identity = regular(path); raw = path.read_bytes(); same(blob(raw), expected, 'wrong historical artifact/record'); require(size is None or len(raw) == size, 'artifact size differs'); watched[path] = (raw, identity)
        retain(out/'build-record.json', watched[record][0]); report['historical_inputs'] = dict(artifact=str(artifact), build_record=str(record), **a)
        approval, expected_new, approval_raw = recipe.approved(ROOT)
        same(approval_raw, git('show', APPROVAL+':'+HERE+'approval.json'), 'external approval differs')
        same([approval['compiler_revision'], approval['member_count'], approval['source_bytes']], [packet['new_profile']['compiler_git'], 38, 369899], 'wrong new source inventory')
        new_root, old_root = out/'new', out/'old'; new_root.mkdir(); old_root.mkdir()
        installed_b, meta_b = recipe.capture(ROOT, new_root); installed_a, meta_a = old_recipe.capture(ROOT, BASELINE, old_root)
        new_profile = decode((installed_b/'profile.json').read_bytes()); recipe.verify_offered_profile(ROOT, new_profile); same(new_profile, expected_new, 'new profile is not externally approved')
        same(meta_b, dict(profile_name=approval['profile_name'], installation=blob(recipe.canonical(expected_new)),
            approval_git=APPROVAL, approval_path=HERE+'approval.json', approval_blob=blob(approval_raw), compiler_revision=approval['compiler_revision'],
            bootstrap_blob=approval['bootstrap']['blob'], member_count=38, source_bytes=369899, members=approval['members']), 'new complete manifest differs')
        # Derive old rows from the unchanged pinned recipe's independently read
        # inventory and addressed Git objects, never the offered bundle.
        inventory_path = 'surface/tests/context/captured-compiler/compiler-inventory.json'
        inventory_raw = git('show', BASELINE+':'+inventory_path); retain(out/'old-inventory.json', inventory_raw); inventory = decode(inventory_raw)
        declarations = [(r['module'], r['path'], r['path'], r['package'], COMPILER_A) for r in inventory['members']]
        declarations += [(name, physical, name.replace('.', '/')+'.py', False, BASELINE) for name, physical in [
            ('surface.tools.sealed_query', 'surface/tools/sealed_query.py'), ('surface.tools.checked_snapshot', 'surface/tools/checked_snapshot.py'),
            ('surface.tools.worker', BRIDGE+'worker.py'), ('surface.tools.profile_data', BRIDGE+'profile_data.py')]]
        old_rows = []; old_members = []
        for name, physical, logical, package, pin in declarations:
            approved_blob = git('rev-parse', pin+':'+physical).decode().strip()
            old_rows.append(dict(module=name, path=logical, package=package, blob=approved_blob))
            old_members.append(dict(module=name, physical=physical, logical=logical, git=pin, blob=approved_blob))
        expected_old = dict(schema='vive-captured-profile/1', namespaces=['surface', 'surface.tools'], entrypoint='surface.tools.worker', members=old_rows)
        same(decode((installed_a/'profile.json').read_bytes()), expected_old, 'old frozen profile differs')
        bootstrap_a = git('show', BASELINE+':surface/tools/captured_loader.py')
        same(meta_a, dict(installation=blob(old_recipe.canonical(expected_old)), producing_revision=BASELINE, bootstrap_blob=blob(bootstrap_a), members=old_members), 'old frozen manifest differs')
        bundles = {}
        for label, directory, metadata, profile, members in [('A', installed_a, meta_a, expected_old, old_members), ('B', installed_b, meta_b, expected_new, approval['members'])]:
            bundle = decode((directory/'bundle.json').read_bytes()); bundles[label] = bundle
            same([r['module'] for r in bundle['members']], [r['module'] for r in members], 'bundle inventory/order differs')
            for row, approved_row in zip(bundle['members'], members):
                raw = base64.b64decode(row['source_b64'], validate=True)
                expected_raw = git('show', approved_row['git']+':'+approved_row['physical'])
                same(raw, expected_raw, 'bundle differs from addressed Git bytes'); same(blob(raw), approved_row['blob'], 'bundle blob differs')
            same((directory/'captured_loader.py').read_bytes(), bootstrap_a, 'trusted bootstrap changed')
            for path in directory.iterdir(): watch(path)
            report['installation_'+label] = dict(manifest=metadata, profile_blob=blob((directory/'profile.json').read_bytes()), bundle_blob=blob((directory/'bundle.json').read_bytes()))
        require(meta_a['installation'] != meta_b['installation'], 'refresh reused old identity')
        # The actual approved compiler tree is copied, not a tiny stand-in.
        # Only its private model copy gets an appended ordinary-import sentinel.
        checkout = out/'checkout'; model = checkout/'surface/compiler/model.py'
        approved_compiler = {r['module']: r for r in approval['members'] if r['module'].startswith('surface.compiler')}
        same(len(approved_compiler), 34, 'private checkout compiler inventory differs')
        for row in bundles['B']['members']:
            if row['module'] not in approved_compiler: continue
            member = approved_compiler[row['module']]
            raw = base64.b64decode(row['source_b64'], validate=True)
            target = checkout/member['logical']
            if target == model:
                target.parent.mkdir(parents=True, exist_ok=True); base_model = raw
            else: retain(target, raw)
        require(base_model.endswith(b'\n'), 'approved model needs its original terminal LF')
        source_b, source_a = base_model+SOURCE_B, base_model+SOURCE_A
        model.write_bytes(source_b)
        retain(out/'cache-source-B.py.txt', source_b); retain(out/'cache-source-A.py.txt', source_a)
        cache = Path(importlib.util.cache_from_source(str(model), optimization='' if sys.flags.optimize == 0 else str(sys.flags.optimize)))
        require(cache.is_relative_to(checkout), 'unreviewed parent pycache prefix escapes owned checkout'); cache.parent.mkdir(parents=True, exist_ok=True)
        current = 'build-valid-test-pyc'; report['cache_recipe'] = dict(source=str(model), cache=str(cache), optimize=sys.flags.optimize, invalidation='UNCHECKED_HASH', outcome='attempted'); save()
        produced = py_compile.compile(str(model), cfile=str(cache), doraise=True, optimize=sys.flags.optimize, invalidation_mode=py_compile.PycInvalidationMode.UNCHECKED_HASH)
        same(str(produced), str(cache), 'wrong optimization cache path'); raw_cache = cache.read_bytes()
        same(raw_cache[:4], importlib.util.MAGIC_NUMBER, 'pyc magic differs'); same(int.from_bytes(raw_cache[4:8], 'little'), 1, 'pyc is not unchecked hash')
        same(raw_cache[8:16], importlib.util.source_hash(source_b), 'pyc header not from sourceB'); model.write_bytes(source_a); watch(model); watch(cache)
        report['cache_recipe'].update(outcome='completed', source_blob=blob(source_a), stale_compiled_source_blob=blob(source_b), original_model_blob=blob(base_model), compiler_members=34, pyc_blob=blob(raw_cache), pyc_bytes=len(raw_cache)); save()
        python = [sys.executable, '-I', '-S', '-B', *(['-O'] if sys.flags.optimize else [])]
        def process(label, argv, cwd):
            nonlocal current
            current = label; guard(); same(label, report['plan'][len(report['actors'])], 'unplanned/reordered actor'); directory = out/'actors'/label; directory.mkdir(parents=True)
            actor = dict(label=label, argv=list(map(str, argv)), cwd=str(cwd), environment=dict(LC_ALL='C', TZ='UTC'), outcome='attempted')
            report['actors'].append(actor); write(directory/'process.json', actor); save()
            try: result = processes.run_process(actor['argv'], cwd=cwd, timeout=600, env=actor['environment'])
            except BaseException as error:
                for key in ('stdout', 'stderr'):
                    value = getattr(error, key, None) or b''; (directory/(key+'.bin')).write_bytes(value.encode() if type(value) is str else value)
                actor.update(outcome=type(error).__name__); write(directory/'process.json', actor); save(); raise
            stdout, stderr = result.stdout.encode(), result.stderr.encode(); (directory/'stdout.bin').write_bytes(stdout); (directory/'stderr.bin').write_bytes(stderr)
            actor.update(outcome='completed', returncode=result.returncode, stdout_bytes=len(stdout), stderr_bytes=len(stderr)); write(directory/'process.json', actor); save(); guard()
            return result.returncode, stdout, stderr, actor
        ordinary_code = 'import sys; sys.path.insert(0, '+repr(str(checkout))+'); from surface.compiler.model import STAMP; print(STAMP)'
        code, stdout, stderr, actor = process('ordinary-cache-B', [*python, '-c', ordinary_code], checkout)
        same(code, 0, 'ordinary import failed'); same(stderr, b'', 'ordinary import wrote stderr'); same(stdout, b'ordinary-B\n', 'ordinary import did not consume valid stale cache')
        actor.update(validated=True, classification='ordinary actual-model import sentinel; not full compiler checking'); save()
        def captured(label, installation, metadata, key, source_path, state_id, overflow=False):
            guard(); selected = reader.selection(oracle, states[state_id]['select'])
            request = dict(schema='internal-captured-bridge-request/1', source=str(source_path), provider=str(provider), artifact=str(artifact), build_record=str(record), selection=selected)
            request_path = retain(out/(label+'-request.json'), json.dumps(request, sort_keys=True, indent=2).encode()+b'\n')
            code, stdout, stderr, actor = process(label, [*python, installation/'captured_loader.py', installation/'profile.json', installation/'bundle.json', request_path], checkout)
            require(not stderr and stdout.endswith(b'\n') and stdout.count(b'\n') == 1 and len(stdout) <= 16384, 'wrong complete frame/streams')
            reply = decode(stdout)
            if overflow:
                same(code, 2, 'long path did not exhaust actual outer framing'); same(reply, dict(status='unavailable', reason='reply-budget'), 'overflow exposed partial/incorrect result')
                same(len(stdout), 52, 'outer refusal is not exact52-byte LF frame'); actor.update(validated=True, classification='actual outer framing refusal'); save(); return
            same(code, 0, 'captured positive process refused'); same(sorted(reply), sorted(packet['output_schemas']['success_outer']['keys']), 'outer schema differs')
            same([reply['status'], reply['installation'], reply['configured_members']], ['ok', metadata['installation'], 38], 'wrong captured installation')
            runtime = reply['runtime']; same([runtime[k] for k in ('implementation', 'version', 'isolated', 'no_site', 'dont_write_bytecode', 'optimize')],
                [sys.implementation.name, list(sys.version_info[:3]), 1, 1, 1, sys.flags.optimize], 'wrong isolated worker mode')
            same(reply['loaded_members'], sorted(set(reply['loaded_members'])), 'loaded inventory duplicates'); require(set(reply['loaded_members']) <= {r['module'] for r in metadata['members']}, 'undeclared loaded module')
            result = reply['result']; same(sorted(result), sorted(packet['output_schemas']['success_inner']['keys']), 'success omitted facts/dependencies')
            same([result['status'], result['query_admission'], result['core_admission'], result['public_basis']], ['collected-internal-captured-bridge', 'checked-provider-observations', 'not-run', False], 'invented authority')
            reader.verify_facts(result['facts'], states[state_id], oracle, str(source_path))
            expected = integrity.expected_dependencies(request, metadata, bundles[key], retained=False)
            if key == 'B': expected['capture'] = dict(installation=metadata['installation'], compiler_revision=approval['compiler_revision'], member_count=38, source_bytes=369899,
                objects=sorted([[r['module'], r['blob']] for r in approval['members']]))
            integrity.verify_dependencies(result['dependencies'], expected)
            actor.update(validated=True, classification='captured positive', checked_queries_worker_reported=result['dependencies']['query']['checked_queries']); save()
        pyc_source = retain(out/'pyc-client/client.vive', client)
        captured('installed-A-A11', installed_a, meta_a, 'A', pyc_source, 'A11')
        captured('installed-B-A11', installed_b, meta_b, 'B', pyc_source, 'A11')
        short_source = retain(out/'short/client.vive', client)
        captured('framing-short-A04', installed_b, meta_b, 'B', short_source, 'A04')
        long_directory = out/'long'; long_directory.mkdir()
        for index in range(9): long_directory /= 'segment'+str(index)+'x'*140; long_directory.mkdir()
        long_source = retain(long_directory/'client.vive', client)
        report['framing_paths'] = dict(short=str(short_source), long=str(long_source), short_utf8_bytes=len(str(short_source).encode()), long_utf8_bytes=len(str(long_source).encode()), source_blob=blob(client), selection=reader.selection(oracle, states['A04']['select']), limits_override=None); save()
        captured('framing-long-A04', installed_b, meta_b, 'B', long_source, 'A04', overflow=True)
        same([a['label'] for a in report['actors']], report['plan'], 'incomplete actor plan'); require(all(a.get('validated') is True for a in report['actors']), 'unvalidated actor'); guard()
        report.update(status='passed-installed-refresh-PYC01-and-complete-framing',
            actual_actor_count=len(report['actors']), captured_positive_responses=sum(a.get('classification') == 'captured positive' for a in report['actors']),
            checked_queries_worker_reported=sum(a.get('checked_queries_worker_reported', 0) for a in report['actors']), no_native_outputs=True)
    except BaseException as error:
        report.update(status='failed', first_failure=dict(stage=current, type=type(error).__name__, message=str(error))); raise
    finally: save()


if __name__ == '__main__': main()
