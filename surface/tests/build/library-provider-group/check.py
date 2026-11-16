"""Frozen-provider group receiver; reused UTF8 histories remain explicitly reused."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PREVIOUS = HERE.parent / 'library-provider'
spec = importlib.util.spec_from_file_location('provider_receiver_controls', PREVIOUS / 'check.py')
previous = importlib.util.module_from_spec(spec)
spec.loader.exec_module(previous)
identity, require = previous.identity, previous.require
from surface.tests.compiler_sources import compiler_paths
from surface.tools.provider_snapshot import decode

DRIVER = '''import hashlib,json,pathlib,subprocess,sys
sys.path.insert(0,sys.argv[1])
from surface.tools.cli import main
from surface.tools import native_library_group,provider_snapshot
config=json.loads(pathlib.Path(sys.argv[2]).read_text())
def record(row):
    with open(config['log'],'a') as stream:stream.write(json.dumps(row)+'\\n')
if config['mode']=='early':
    def query(*args,**kwargs):
        record(dict(event='unexpected-provider-query'));raise RuntimeError('unexpected provider query')
    provider_snapshot.capture=query
def command(args,*,timeout=60):
    args=list(map(str,args));mode=config['mode']
    mutate=(mode=='provider-ABA' and 'export-many' in args) or (mode not in ('provider-ABA','early') and '-shared' in args)
    target=pathlib.Path(config['target']);before=target.read_bytes() if mutate else None
    if mutate:
        if mode.startswith('provider'):old,new=b'set out 11',b'set out 91'
        elif mode=='source-ABA':old,new=b'return value;',b'return 0;'
        else:old,new=before,before+b'\\n// original input changed during CC\\n'
        if old not in before:raise RuntimeError('missing mutation sentinel')
        target.write_bytes(before.replace(old,new))
        record(dict(event='mutated',mode=mode,target=str(target),before=hashlib.sha256(before).hexdigest(),during=hashlib.sha256(target.read_bytes()).hexdigest(),argv=args))
    try:
        result=subprocess.run(args,cwd=native_library_group.CORE,capture_output=True,text=True,timeout=timeout)
        record(dict(argv=args,cwd=str(native_library_group.CORE),exit=result.returncode,stdout=result.stdout,stderr=result.stderr))
        if result.returncode:raise RuntimeError(f'tool failed ({result.returncode}): {args[0]}\\n{result.stderr[-3000:]}')
        return result.stdout
    finally:
        if mutate and mode.endswith('ABA'):
            target.write_bytes(before);record(dict(event='restored',sha256=hashlib.sha256(target.read_bytes()).hexdigest()))
native_library_group.command=command
sys.exit(main(sys.argv[3:]))
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    def git(*argv):
        return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()
    head = git('rev-parse', 'HEAD')
    require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    cc, readelf = shutil.which(args.cc), shutil.which('readelf')
    require(cc is not None and args.lake.is_absolute(), 'require C compiler and absolute pinned Lake')
    cc = str(Path(cc).absolute())
    cases_path = ROOT / 'surface/tests/libraries/utf8/CASES.json'
    standard = ROOT / 'surface/std/utf8.vive'
    old_group = HERE.parent / 'library-group'
    frozen = [('3e82b4c34', HERE / name) for name in ('CONTRACT.md', 'CASES.json', 'ADOPTION.json', 'source.vive', 'consumer.c', 'utf8.c')]
    frozen += [('b3f1579bb', p) for p in sorted((PREVIOUS / 'provider').glob('*.vive'))]
    frozen += [('133cc812d', PREVIOUS / name) for name in ('utf8.vive', 'ADDITIONS.json')]
    frozen += [('1e1b1e4b9', cases_path), ('edbe6f2b9', PREVIOUS / 'source.vive'), ('b3f1579bb', PREVIOUS / 'consumer.c')]
    frozen += [('8cdac0e74', old_group / name) for name in ('modules/entry.vive', 'modules/consumer.c')]
    frozen += [('89518cd9b', old_group / 'modules/values.vive')]
    for revision, path in frozen:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'fixture differs: {path}')
    guarded = compiler_paths(ROOT)
    guarded += [ROOT / p for p in git('ls-files', 'surface/tools').splitlines()
                if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in frozen] + list((ROOT / 'core/runtime').glob('*.h'))
    guarded += [Path(__file__), PREVIOUS / 'check.py', standard, ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE']
    identities = {str(p.relative_to(ROOT)): identity(p) for p in sorted(set(guarded))}
    require(not git('status', '--porcelain', '--', *identities), 'guarded sources must be committed and clean')
    tools = {n: ROOT / 'core/.lake/build/bin' / n for n in ('surfaceCompiler', 'vive', 'nativeC', 'declarations')}
    tools.update(cc=Path(cc), lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    if readelf: tools['readelf'] = Path(readelf)
    tool_ids = {name: dict(path=str(path), **identity(path)) for name, path in tools.items()}
    cases = json.loads((HERE / 'CASES.json').read_text()); utf8 = json.loads(cases_path.read_text())
    require(len(cases['word_calls']) == 4 and len(cases['utf8']['subset']) == 9 and len(utf8['validation']) == 33 and len(utf8['windows']) == 6, 'require frozen cohorts')
    report = dict(status='running', revision=head, inputs=identities, tools=tool_ids, commands=[], bundles=[], controls=[], providers=[], retired_binaries=[],
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in frozen], core_tool_build_provenance='UNKNOWN: exact prebuilt executable hashes only',
        canonical_std=dict(path=str(standard.relative_to(ROOT)), git_revision=head, blob=git('rev-parse', f'{head}:surface/std/utf8.vive'), statement='Current committed canonical module; no inferred historical freeze'),
        consumer_generator=dict(path=str((PREVIOUS / 'check.py').relative_to(ROOT)), git_revision=head, blob=git('rev-parse', f'{head}:surface/tests/build/library-provider/check.py'), adaptation='Only replace vive_entry with selected vive_validate/window/valid; preserve every frozen literal and canary assertion'),
        adoption=json.loads((HERE / 'ADOPTION.json').read_text()),
        cohorts='Four word inputs reused across scalar/Result roots:8 assertions x4 routes=32. UTF8:9 subset assertions x2 plus original33+6+33 x2=162; additive window context reuses U03 numerical answer. No new UTF8 holdouts.',
        optimization_assignment='Word run/raw uses O2, raw/run uses Os in each call mode; order/optimization co-vary, with no isolated optimization claim. UTF8 uses O2.',
        omitted_reused_controls='Original #403/#405 publication/destination/namespace receipts and #404 staged-closure helper units retained, not rerun here. Broader unsupported profiles remain separate focused unit gates.',
        limits='Group-wide provider snapshot covers every ordered entry; not independent per-entry captures. No new ABI/grant, sharing/performance/deployment, native theorem or whole-agent/token claim. Preserve historical #405 provider refusal under explicit ADOPTION.')
    def save():
        (out / 'report.tmp').write_text(json.dumps(report, indent=2) + '\n'); (out / 'report.tmp').replace(out / 'report.json')
    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
        require(all(identity(ROOT / p) == value for p, value in identities.items()), 'guarded input changed')
        require(all(identity(tools[n]) == {k: v for k, v in value.items() if k != 'path'} for n, value in tool_ids.items()), 'execution tool changed')
    def run(argv, expected=(0,), env=None):
        guard(); argv = list(map(str, argv))
        try: result = subprocess.run(argv, cwd=ROOT, env=env, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(argv=argv, outcome='timeout', stdout=repr(error.stdout), stderr=repr(error.stderr))); save(); raise
        report['commands'].append(dict(argv=argv, cwd=str(ROOT), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
        require(result.returncode in expected, f'unexpected exit {result.returncode}: {result.stderr}')
        guard(); return result
    driver, recorder = out / 'mutation-driver.py', out / 'cc-recorder.py'
    driver.write_text(DRIVER); recorder.write_text(previous.CC_RECORDER); recorder.chmod(0o755)
    report['generated_drivers'] = {p.name: identity(p) for p in (driver, recorder)}
    environment = dict(os.environ, CC=str(recorder), VIVE_REAL_CC=cc, VIVE_CC_LOG=str(out / 'cc-commands.jsonl'))
    def launch(label, mode, target=None):
        config, log = out / (label + '.config.json'), out / (label + '.commands.jsonl')
        config.write_text(json.dumps(dict(mode=mode, target=str(target), log=str(log))))
        return [sys.executable, '-B', driver, ROOT, config], log
    def build(source, provider, destination, entries, calls='inline', opt='2', extra=(), expected=(0,), prefix=None):
        argv = [*(prefix or [ROOT / 'surface/vive']), 'build-lib', source, '--output', destination, '--calls', calls, '--opt', opt, '--entries', *entries, *extra]
        if provider: argv += ['--core-library', provider, '--core-query', 'compiled', '--lake', args.lake]
        return run(argv, expected, environment)
    provider_ids = {}
    def api(source, provider, entries):
        return {e: json.loads(run([ROOT / 'surface/vive', 'api', source, '--entry', e, '--core-library', provider, '--core-query', 'compiled', '--lake', args.lake]).stdout) for e in entries}
    def verify(destination, entries, calls, opt, apis, provider=None, source_files=None):
        manifest = json.loads((destination / 'manifest.json').read_text())
        require(manifest['schema_version'] == 1 and manifest['status'] == 'built-native-library-group' and manifest['header'] == 'vive.h' and manifest['library'] == 'libvive.so' and manifest['calls'] == calls and manifest['optimization'] == opt, 'wrong group manifest')
        expected = [dict(entry=e, symbol='vive_' + e, header='vive_' + e + '.h', api='vive_' + e + '.api.json', fingerprint=apis[e]['fingerprint']) for e in entries]
        require(manifest['entries'] == expected, 'wrong ordered entry/API mapping')
        for item in expected: require(json.loads((destination / item['api']).read_text()) == apis[item['entry']], 'selected canonical API mismatch')
        require(set(manifest['files']) == {p.name for p in destination.iterdir()} - {'manifest.json'}, 'manifest membership mismatch')
        require(set(manifest['files']) == {'libvive.so', 'vive.h', 'VIVE-LICENSE.txt', 'VIVE-NOTICE.txt', *(i['header'] for i in expected), *(i['api'] for i in expected)}, 'wrong distribution inventory')
        for name, info in manifest['files'].items(): require(all(identity(destination / name)[k] == info[k] for k in ('bytes', 'sha256')), 'artifact identity mismatch')
        umbrella = (destination / 'vive.h').read_text()
        require(re.findall(r'^#include "([^"]+)"', umbrella, re.M) == [i['header'] for i in expected] and all(not l.strip() or l.lstrip().startswith(('#', '/*', '*', '//')) for l in umbrella.splitlines()), 'wrong include-only header')
        if provider:
            authority = provider_ids[str(Path(provider).resolve())]
            require(manifest['provider']['provider_revision'] == authority['revision'] and manifest['provider']['provider_files'] == len(authority['sources']) and manifest['provider']['source_files'] == source_files, 'wrong whole-group provider scope')
        else: require('provider' not in manifest, 'Source-only regression acquired provider provenance')
        return manifest
    def consume(destination, caller, label, count):
        binary = out / (label + '-consumer')
        run([cc, '-std=c11', '-O2', '-I', destination, caller, '-L', destination, '-lvive', '-Wl,-rpath,' + str(destination), '-o', binary])
        result = run([binary])
        if readelf: run([readelf, '-d', destination / 'libvive.so']); run([readelf, '-d', binary])
        report['bundles'].append(dict(name=label, bundle=destination.name, asserted_calls=count, consumer_exit=0, stdout=result.stdout, consumer=identity(binary), files={p.name: identity(p) for p in destination.iterdir()}, manifest=json.loads((destination / 'manifest.json').read_text()))); save()
    def word_project(label):
        base = out / label; base.mkdir(); shutil.copy2(HERE / 'source.vive', base / 'source.vive'); shutil.copytree(PREVIOUS / 'provider', base / 'provider')
        return base
    def utf8_project(label):
        base = out / label; (base / 'std').mkdir(parents=True); shutil.copy2(PREVIOUS / 'utf8.vive', base / 'source.vive'); shutil.copy2(standard, base / 'std/utf8.vive')
        return base
    save()
    try:
        for provider in (PREVIOUS / 'provider/root.vive', ROOT / 'core/std/utf8.vive'):
            captured = decode(provider, json.loads(run([tools['declarations'], '--snapshot', provider]).stdout))
            for name, _ in captured.sources:
                relative = str(Path(name).relative_to(ROOT)); require(not git('status', '--porcelain', '--', relative), 'provider input dirty'); identities[relative] = identity(Path(name))
            evidence = dict(entry=captured.entry, revision=captured.revision, sources=[n for n, _ in captured.sources])
            report['providers'].append(evidence); provider_ids[captured.entry] = evidence
        for name in identities:
            target = out / 'captured' / name; target.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, target)
        run([cc, '--version'])
        word_provider = PREVIOUS / 'provider/root.vive'; entries = cases['word_entries']
        word_apis = api(HERE / 'source.vive', word_provider, entries)
        for calls in ('inline', 'shared'):
            for order in cases['selection_orders']:
                opt = '2' if order == entries else 's'; label = 'word-' + calls + '-' + '-'.join(order); destination = out / label
                build(HERE / 'source.vive', word_provider, destination, order, calls, opt)
                verify(destination, order, calls, opt, word_apis, word_provider, 1); consume(destination, HERE / 'consumer.c', label, 8)
        utf = utf8_project('utf8-project'); utf_provider = ROOT / 'core/std/utf8.vive'; utf_entries = cases['utf8']['entries']
        utf_apis = api(utf / 'source.vive', utf_provider, utf_entries)
        for calls in ('inline', 'shared'):
            label = 'utf8-' + calls; destination = out / label
            build(utf / 'source.vive', utf_provider, destination, utf_entries, calls)
            verify(destination, utf_entries, calls, '2', utf_apis, utf_provider, 2); consume(destination, HERE / 'utf8.c', label + '-subset', 9)
            for entry, rows in [('validate', utf8['validation']), ('window', utf8['windows']), ('valid', utf8['validation'])]:
                caller = out / (label + '-' + entry + '.c')
                caller.write_text(previous.utf8_consumer(rows, entry == 'valid').replace('vive_entry', 'vive_' + entry))
                consume(destination, caller, label + '-' + entry + '-original', len(rows))
        for mode in ('provider-ABA', 'source-ABA', 'root-stale', 'provider-stale', 'dependency-stale'):
            if mode == 'dependency-stale':
                base = utf8_project(mode); provider, selected, target = utf_provider, utf_entries, base / 'std/utf8.vive'
            else:
                base = word_project(mode); provider, selected = base / 'provider/root.vive', entries
                target = base / 'provider/left.vive' if mode.startswith('provider') else base / 'source.vive'
            if mode.endswith('ABA'):
                captured = decode(provider, json.loads(run([tools['declarations'], '--snapshot', provider]).stdout))
                evidence = dict(entry=captured.entry, revision=captured.revision, sources=[n for n, _ in captured.sources], scope='temporary original ABA project')
                provider_ids[captured.entry] = evidence; report['providers'].append(evidence)
            before = identity(target); prefix, log = launch(mode, mode, target); destination = out / (mode + '-bundle')
            result = build(base / 'source.vive', provider, destination, selected, prefix=prefix, expected=(0,) if mode.endswith('ABA') else (2,))
            events = [json.loads(line) for line in log.read_text().splitlines()]
            require(any(e.get('event') == 'mutated' for e in events), 'mutation did not run')
            if mode.endswith('ABA'):
                require(identity(target) == before and any(e.get('event') == 'restored' for e in events), 'ABA not restored')
                verify(destination, entries, 'inline', '2', word_apis, provider, 1); consume(destination, HERE / 'consumer.c', mode, 8)
            else: require(not destination.exists() and 'S_STALE' in result.stderr and identity(target) != before, 'continuing edit not refused')
            report['controls'].append(dict(mode=mode, exit=result.returncode, before=before, after=identity(target), events=events)); save()
        for mode in ('private-scope', 'absolute-import', 'symlink-import'):
            base = word_project(mode); provider = base / 'provider/root.vive'; text = provider.read_text()
            if mode == 'private-scope': text = text.replace('call left a', 'call piece a')
            elif mode == 'absolute-import': text = text.replace('import left.vive', 'import ' + str(base / 'provider/left.vive'))
            else:
                (base / 'provider/alias.vive').symlink_to('left.vive'); text = text.replace('import left.vive', 'import alias.vive')
            provider.write_text(text); destination = out / (mode + '-bundle'); result = build(base / 'source.vive', provider, destination, entries, expected=(2, 3))
            marker = {'private-scope': 'private', 'absolute-import': 'relative .vive import', 'symlink-import': 'cannot load'}[mode]
            require(not destination.exists() and marker in result.stderr, 'missing provider refusal')
            report['controls'].append(dict(mode=mode, reused_meaning='#404 negative actor', exit=result.returncode, diagnostic=result.stderr, completed_bundle=False)); save()
        early = [('empty', [], []), ('nine', ['n' + str(i) for i in range(9)], []), ('duplicate', ['run', 'run'], []), ('invalid', ['../run'], []), ('casefold', ['read', 'Read'], []), ('entry-conflict', entries, ['--entry', 'run']), ('name-conflict', entries, ['--export-name', 'vive_custom'])]
        for label, selected, extra in early:
            prefix, log = launch('early-' + label, 'early'); destination = out / ('early-' + label + '-bundle')
            result = build(HERE / 'source.vive', word_provider, destination, selected, extra=extra, prefix=prefix, expected=(2, 3))
            require(not destination.exists() and not log.exists(), 'structural refusal reached provider capture or group native command')
            report['controls'].append(dict(mode='early-' + label, exit=result.returncode, provider_capture_spy_calls=0, group_backend_command_calls=0, diagnostic=result.stderr)); save()
        destination = out / 'old-source-group'; old_entries = ['square', 'advance']
        old_apis = {e: json.loads(run([ROOT / 'surface/vive', 'api', old_group / 'modules/entry.vive', '--entry', e]).stdout) for e in old_entries}
        build(old_group / 'modules/entry.vive', None, destination, old_entries); verify(destination, old_entries, 'inline', '2', old_apis); consume(destination, old_group / 'modules/consumer.c', 'old-source-group', 6)
        destination = out / 'old-single-provider'
        run([ROOT / 'surface/vive', 'build-lib', PREVIOUS / 'source.vive', '--entry', 'run', '--output', destination, '--core-library', word_provider, '--core-query', 'compiled', '--lake', args.lake], env=environment)
        manifest = json.loads((destination / 'manifest.json').read_text())
        require(manifest['status'] == 'built-native-library' and manifest['symbol'] == 'vive_entry' and manifest['header'] == 'vive_entry.h' and manifest['api'] == 'api.json' and 'entries' not in manifest, 'old single-entry contract changed')
        consume(destination, PREVIOUS / 'consumer.c', 'old-single-provider', 4)
        guard(); report.update(status='passed', word_group_bundles=4, word_repeated_assertions=32, utf8_group_bundles=2, utf8_subset_repeated_assertions=18, utf8_original_reused_assertions=144, utf8_total_repeated_assertions=162)
    except BaseException as error:
        report.update(status='failed', error=repr(error)); raise
    finally:
        # Synchronous subprocess consumers have finished before any owned ELF retires.
        for path in sorted(out.rglob('*')):
            if path.is_file() and not path.is_symlink():
                with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
                if elf: report['retired_binaries'].append(dict(path=str(path.relative_to(out)), **identity(path))); path.unlink()
        log = out / 'cc-commands.jsonl'
        report['compiler_commands'] = [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []
        report['retired_logical_bytes'] = sum(row['bytes'] for row in report['retired_binaries'])
        report['retired_allocated_bytes'] = sum(row['allocated_bytes'] for row in report['retired_binaries']); save()
    print('PASS: four word groups/32 assertions; two UTF8 groups/162 reused assertions; staged all-root and freshness controls; old controls')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
