"""Frozen multi-entry native library receiver; repeated routes are not holdouts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.compiler_sources import compiler_paths


def require(condition, message):
    if not condition:
        raise ValueError(message)


def identity(path):
    info = path.stat()
    return dict(bytes=info.st_size, allocated_bytes=info.st_blocks * 512,
                mode=stat.S_IMODE(info.st_mode), sha256=hashlib.sha256(path.read_bytes()).hexdigest())


DRIVER = '''import hashlib,json,pathlib,subprocess,sys
sys.path.insert(0,sys.argv[1])
from surface.tools.cli import main
from surface.tools import native_library_group
config=json.loads(pathlib.Path(sys.argv[2]).read_text())
def record(row):
    with open(config['log'],'a') as stream:stream.write(json.dumps(row)+'\\n')
def command(args,*,timeout=60):
    args=list(map(str,args));mode=config['mode']
    if mode=='wrong-entry' and 'export-many' in args:
        original=list(args);start=args.index('export-many')+3
        if args[start+1]!='vive_square' or args[start+3]!='vive_advance':raise RuntimeError('unexpected swap targets')
        args[start+1],args[start+3]=args[start+3],args[start+1]
        record(dict(event='swapped',before=original,after=args,unchanged_value_root_flags=args[start+4:]))
    if mode=='stale' and '-shared' in args:
        target=pathlib.Path(config['target']);before=target.read_bytes()
        target.write_bytes(before+b'\\n// original changed during C compilation\\n')
        record(dict(event='mutated',target=str(target),before=hashlib.sha256(before).hexdigest(),after=hashlib.sha256(target.read_bytes()).hexdigest()))
    result=subprocess.run(args,cwd=native_library_group.CORE,capture_output=True,text=True,timeout=timeout)
    record(dict(argv=args,cwd=str(native_library_group.CORE),exit=result.returncode,stdout=result.stdout,stderr=result.stderr))
    if result.returncode:raise RuntimeError(f'tool failed ({result.returncode}): {args[0]}\\n{result.stderr[-3000:]}')
    return result.stdout
native_library_group.command=command
sys.exit(main(sys.argv[3:]))
'''
CC_RECORDER = '''#!/usr/bin/env python3
import json,os,subprocess,sys
args=[os.environ['VIVE_REAL_CC'],*sys.argv[1:]]
failed=os.environ.get('VIVE_CC_FAIL')=='1'
if failed:code,stdout,stderr=7,'','intentional compiler failure 7\\n'
else:
    result=subprocess.run(args,capture_output=True,text=True)
    code,stdout,stderr=result.returncode,result.stdout,result.stderr
with open(os.environ['VIVE_CC_LOG'],'a') as stream:stream.write(json.dumps(dict(argv=args,cwd=os.getcwd(),compiler_invoked=not failed,exit=code,stdout=stdout,stderr=stderr))+'\\n')
sys.stdout.write(stdout);sys.stderr.write(stderr);sys.exit(code)
'''


def snapshot(path):
    if path.is_symlink():
        return dict(symlink=os.readlink(path), target=snapshot(path.resolve()) if path.exists() else None)
    if path.is_dir():
        return dict(mode=stat.S_IMODE(path.stat().st_mode), files={p.name: snapshot(p) for p in sorted(path.iterdir())})
    return identity(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    def git(*argv):
        return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()
    head = git('rev-parse', 'HEAD')
    require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    cc, readelf = shutil.which(args.cc), shutil.which('readelf')
    require(cc is not None, 'C compiler unavailable')
    cc = str(Path(cc).absolute())
    frozen = [('8cdac0e74', HERE / name) for name in ('CONTRACT.md', 'CASES.json', 'plain.vive', 'plain.c', 'modules/entry.vive', 'modules/consumer.c')]
    frozen += [('89518cd9b', HERE / name) for name in ('modules/values.vive', 'CORRECTIONS.md')]
    old = HERE.parent / 'library'
    frozen += [('61835b376', old / ('scalar' + ext)) for ext in ('.vive', '.c')]
    provider_source = HERE.parent / 'library-provider/source.vive'
    provider = HERE.parent / 'library-provider/provider/root.vive'
    frozen += [('edbe6f2b9', provider_source), ('b3f1579bb', provider)]
    for revision, path in frozen:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'fixture differs: {path}')
    guarded = compiler_paths(ROOT)
    guarded += [ROOT / p for p in git('ls-files', 'surface/tools').splitlines()
                if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in frozen] + list((ROOT / 'core/runtime').glob('*.h'))
    guarded += [Path(__file__), ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE']
    identities = {str(p.relative_to(ROOT)): identity(p) for p in sorted(set(guarded))}
    require(not git('status', '--porcelain', '--', *identities), 'guarded sources must be committed and clean')
    tools = {n: ROOT / 'core/.lake/build/bin' / n for n in ('surfaceCompiler', 'vive', 'nativeC')}
    tools.update(cc=Path(cc), python=Path(sys.executable).resolve())
    if readelf: tools['readelf'] = Path(readelf)
    tool_ids = {name: dict(path=str(path), **identity(path)) for name, path in tools.items()}
    cases = json.loads((HERE / 'CASES.json').read_text())
    require(len(cases['plain']['calls']) == 16 and len(cases['modules']['calls']) == 6, 'require frozen22 assertions')
    report = dict(status='running', revision=head, inputs=identities, tools=tool_ids, commands=[], bundles=[], controls=[], retired_binaries=[],
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in frozen], core_tool_build_provenance='UNKNOWN: exact prebuilt executable hashes only',
        reuse='22 manual assertions repeated under inline/shared and O2/Os =88 main matrix checks; mutation/wrong-entry controls reuse original consumers. Publication and old scalar controls reuse #403.',
        correction='Original module check exits2/S_IMPORT at /tmp/vive-native-group-source-baseline.json; only imported module declaration corrected at89518cd9b. Original22 literal oracles/C callers unchanged; see captured CORRECTIONS.md.',
        limits='Generated per-root Core headers; no new ABI, fresh Core build, native theorem, performance/deployment or whole-agent/token claim. Selection and manifest checks do not prove cross-root sharing.')
    def save():
        (out / 'report.tmp').write_text(json.dumps(report, indent=2) + '\n'); (out / 'report.tmp').replace(out / 'report.json')
    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
        require(all(identity(ROOT / p) == value for p, value in identities.items()), 'guarded input changed')
        require(all(identity(tools[n]) == {k: v for k, v in value.items() if k != 'path'} for n, value in tool_ids.items()), 'tool changed')
    def run(argv, expected=(0,), env=None):
        guard(); argv = list(map(str, argv))
        try: result = subprocess.run(argv, cwd=ROOT, env=env, capture_output=True, text=True, timeout=300)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(argv=argv, outcome='timeout', stdout=repr(error.stdout), stderr=repr(error.stderr))); save(); raise
        report['commands'].append(dict(argv=argv, cwd=str(ROOT), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
        require(expected is None or result.returncode in expected, f'unexpected exit {result.returncode}: {result.stderr}')
        guard(); return result
    driver, recorder = out / 'command-driver.py', out / 'cc-recorder.py'
    driver.write_text(DRIVER); recorder.write_text(CC_RECORDER); recorder.chmod(0o755)
    report['generated_drivers'] = {p.name: identity(p) for p in (driver, recorder)}
    environment = dict(os.environ, CC=str(recorder), VIVE_REAL_CC=cc, VIVE_CC_LOG=str(out / 'cc-commands.jsonl'))
    def prefix(label, mode='observe', target=None):
        config, log = out / (label + '.config.json'), out / (label + '.commands.jsonl')
        config.write_text(json.dumps(dict(mode=mode, target=str(target), log=str(log))))
        return [sys.executable, '-B', driver, ROOT, config], log
    def build(source, destination, entries, calls='inline', opt='2', extra=(), expected=(0,), command='build-lib', launch=None, env=None):
        return run([*(launch or [ROOT / 'surface/vive']), command, source, '--output', destination,
                    '--calls', calls, '--opt', opt, '--entries', *entries, *extra], expected, env or environment)
    def verify(destination, entries, calls, opt, apis):
        manifest = json.loads((destination / 'manifest.json').read_text())
        require(manifest['schema_version'] == 1 and manifest['status'] == 'built-native-library-group' and
                manifest['header'] == 'vive.h' and manifest['library'] == 'libvive.so' and
                manifest['calls'] == calls and manifest['optimization'] == opt, 'wrong group manifest')
        expected = [dict(entry=e, symbol='vive_' + e, header='vive_' + e + '.h', api='vive_' + e + '.api.json', fingerprint=apis[e]['fingerprint']) for e in entries]
        require(manifest['entries'] == expected, 'wrong selected entry/header/API mapping')
        for item in expected:
            require(json.loads((destination / item['api']).read_text()) == apis[item['entry']], 'wrong selected API')
        require(set(manifest['files']) == {p.name for p in destination.iterdir()} - {'manifest.json'}, 'manifest membership mismatch')
        require(set(manifest['files']) == {'libvive.so', 'vive.h', 'VIVE-LICENSE.txt', 'VIVE-NOTICE.txt', *(i['header'] for i in expected), *(i['api'] for i in expected)}, 'unexpected distribution files')
        for name, info in manifest['files'].items():
            require(all(identity(destination / name)[key] == info[key] for key in ('bytes', 'sha256')), 'artifact identity mismatch')
        umbrella = (destination / 'vive.h').read_text()
        require(re.findall(r'^#include "([^"]+)"', umbrella, re.M) == [i['header'] for i in expected], 'wrong umbrella includes')
        require(all(not line.strip() or line.lstrip().startswith(('#', '/*', '*', '//')) for line in umbrella.splitlines()), 'umbrella contains authored declarations')
        return manifest
    def consume(destination, caller, label, expected=(0,)):
        binary = out / (label + '-consumer')
        run([cc, '-std=c11', '-O2', '-I', destination, caller, '-L', destination, '-lvive', '-Wl,-rpath,' + str(destination), '-o', binary])
        result = run([binary], expected)
        if readelf:
            run([readelf, '-d', destination / 'libvive.so']); run([readelf, '-d', binary])
        return result, identity(binary)
    def record_bundle(destination, label, manifest, consumer, count, exit=0):
        report['bundles'].append(dict(name=label, manifest=manifest, asserted_calls=count, consumer_exit=exit,
            files={p.name: identity(p) for p in destination.iterdir()}, consumer=consumer)); save()
    save()
    try:
        for name in identities:
            target = out / 'captured' / name; target.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, target)
        run([cc, '--version'])
        apis = {}
        for graph in ('plain', 'modules'):
            source = HERE / ('plain.vive' if graph == 'plain' else 'modules/entry.vive')
            apis[graph] = {entry: json.loads(run([ROOT / 'surface/vive', 'api', source, '--entry', entry]).stdout) for entry in cases[graph]['entries']}
            caller = HERE / ('plain.c' if graph == 'plain' else 'modules/consumer.c')
            for calls in ('inline', 'shared'):
                for opt in ('2', 's'):
                    label = f'{graph}-{calls}-O{opt}'; destination = out / label
                    build(source, destination, cases[graph]['entries'], calls, opt)
                    manifest = verify(destination, cases[graph]['entries'], calls, opt, apis[graph])
                    result, consumer = consume(destination, caller, label)
                    record_bundle(destination, label, manifest, consumer, len(cases[graph]['calls']))
        temp = out / 'negative-sources'; temp.mkdir()
        collision = temp / 'collision.vive'
        collision.write_text((HERE / 'plain.vive').read_text() + '\npub read(n:N)->N{return n;}\npub Read(n:N)->N{return n;}\n')
        unsupported = temp / 'unsupported.vive'
        prototype = next(line for line in provider_source.read_text().splitlines() if line.startswith('mix('))
        unsupported.write_text((HERE / 'plain.vive').read_text() + '\n' + prototype + '\n')
        private = temp / 'private'; shutil.copytree(HERE / 'modules', private)
        with (private / 'entry.vive').open('a') as stream: stream.write('\npub exposed(n:v.N)->v.R{return v.helper(n);}\n')
        negative_rows = [
            ('empty', HERE / 'plain.vive', [], [], 'build-lib'),
            ('too-many', HERE / 'plain.vive', ['n' + str(i) for i in range(9)], [], 'build-lib'),
            ('duplicate', HERE / 'plain.vive', ['increase', 'increase'], [], 'build-lib'),
            ('unknown', HERE / 'plain.vive', ['increase', 'missing'], [], 'build-lib'),
            ('private', HERE / 'plain.vive', ['increase', 'hidden'], [], 'build-lib'),
            ('invalid-name', HERE / 'plain.vive', ['../increase'], [], 'build-lib'),
            ('casefold-collision', collision, ['read', 'Read'], [], 'build-lib'),
            ('module-private', private / 'entry.vive', ['square', 'exposed'], [], 'build-lib'),
            ('unselected-unsupported', unsupported, ['increase'], [], 'build-lib'),
            ('entry-mix', HERE / 'plain.vive', ['increase', 'flip'], ['--entry', 'increase'], 'build-lib'),
            ('export-name-mix', HERE / 'plain.vive', ['increase', 'flip'], ['--export-name', 'vive_custom'], 'build-lib'),
            ('provider', HERE / 'plain.vive', ['increase'], ['--core-library', provider], 'build-lib')]
        negative_rows += [('other-' + command, HERE / 'plain.vive', ['increase'], [], command) for command in ('check', 'run', 'emit-core-export')]
        for label, source, entries, extra, command in negative_rows:
            launch, log = prefix(label); destination = out / (label + '-bundle')
            result = build(source, destination, entries, extra=extra, command=command, launch=launch, expected=(2, 3))
            require(not destination.exists() and not log.exists(), f'{label} reached native tools or published output')
            report['controls'].append(dict(mode=label, exit=result.returncode, before_native_tools=True, completed_bundle=False, diagnostic=result.stderr)); save()
        destinations = out / 'existing'; destinations.mkdir()
        for kind in ('file', 'emptydir', 'nonemptydir', 'symlink', 'danglinglink'):
            destination = destinations / kind
            if kind == 'file': destination.write_text('preserve existing bytes\n')
            elif kind.endswith('dir'):
                destination.mkdir()
                if kind == 'nonemptydir': (destination / 'keep').write_text('preserve\n')
            else: destination.symlink_to(destinations / ('file' if kind == 'symlink' else 'missing'))
            before = snapshot(destination)
            result = build(HERE / 'plain.vive', destination, ['increase'], expected=(3,))
            require(snapshot(destination) == before, f'existing {kind} changed')
            report['controls'].append(dict(mode='destination-' + kind, reused_from='#403', unchanged=True, before=before, exit=result.returncode)); save()
        destination = out / 'cc-failure-bundle'
        result = build(HERE / 'plain.vive', destination, ['increase', 'flip'], expected=(3,), env=dict(environment, VIVE_CC_FAIL='1'))
        require(not destination.exists() and 'intentional compiler failure 7' in result.stderr, 'CC failure not refused')
        report['controls'].append(dict(mode='compiler-failure', compiler_exit=7, exit=result.returncode, completed_bundle=False)); save()
        for part in ('root', 'dependency'):
            base = out / ('stale-' + part); shutil.copytree(HERE / 'modules', base)
            target = base / ('entry.vive' if part == 'root' else 'values.vive'); before = identity(target)
            launch, log = prefix('stale-' + part, 'stale', target); destination = out / ('stale-' + part + '-bundle')
            result = build(base / 'entry.vive', destination, cases['modules']['entries'], launch=launch, expected=(2,))
            events = [json.loads(line) for line in log.read_text().splitlines()]
            require(not destination.exists() and 'S_STALE' in result.stderr and identity(target) != before and any(e.get('event') == 'mutated' for e in events), 'Source staleness not refused')
            report['controls'].append(dict(mode='stale-' + part, exit=result.returncode, events=events, before=before, after=identity(target), completed_bundle=False)); save()
        launch, log = prefix('wrong-entry', 'wrong-entry'); destination = out / 'wrong-entry-bundle'
        build(HERE / 'modules/entry.vive', destination, cases['modules']['entries'], launch=launch)
        manifest = verify(destination, cases['modules']['entries'], 'inline', '2', apis['modules'])
        fail_line = next(i for i, line in enumerate((HERE / 'modules/consumer.c').read_text().splitlines(), 1) if 'vive_square(0)' in line)
        result, consumer = consume(destination, HERE / 'modules/consumer.c', 'wrong-entry', expected=(fail_line,))
        events = [json.loads(line) for line in log.read_text().splitlines()]
        require(any(e.get('event') == 'swapped' for e in events), 'wrong-entry mutation did not run')
        record_bundle(destination, 'wrong-entry', manifest, consumer, 0, result.returncode)
        report['controls'].append(dict(mode='wrong-entry', consumer_exit=result.returncode, expected_assertion_line=fail_line, unchanged_frozen_oracle=True, events=events)); save()
        destination = out / 'single-entry-403'
        run([ROOT / 'surface/vive', 'build-lib', old / 'scalar.vive', '--entry', 'run', '--output', destination], env=environment)
        manifest = json.loads((destination / 'manifest.json').read_text())
        require(manifest['status'] == 'built-native-library' and manifest['symbol'] == 'vive_entry' and manifest['header'] == 'vive_entry.h' and manifest['api'] == 'api.json' and 'entries' not in manifest, 'single-entry contract changed')
        result, consumer = consume(destination, old / 'scalar.c', 'single-entry-403')
        record_bundle(destination, 'single-entry-403', manifest, consumer, 3)
        guard(); report.update(status='passed', main_matrix_bundles=8, main_matrix_repeated_assertions=88, independent_frozen_histories=22)
    except BaseException as error:
        report.update(status='failed', error=repr(error)); raise
    finally:
        # Each synchronous compiler/consumer subprocess has exited before retirement.
        for path in sorted(out.rglob('*')):
            if path.is_file() and not path.is_symlink():
                with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
                if elf: report['retired_binaries'].append(dict(path=str(path.relative_to(out)), **identity(path))); path.unlink()
        log = out / 'cc-commands.jsonl'
        report['compiler_commands'] = [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []
        report['retired_logical_bytes'] = sum(row['bytes'] for row in report['retired_binaries'])
        report['retired_allocated_bytes'] = sum(row['allocated_bytes'] for row in report['retired_binaries']); save()
    print('PASS: eight group bundles/88 repeated assertions; selection/publication/freshness controls; wrong-entry detected; old scalar passes')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
