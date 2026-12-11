"""Frozen provider build-lib assertions and staging controls; no fresh Core build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.compiler_sources import compiler_paths
from surface.tools.provider_snapshot import decode


def require(condition, message):
    if not condition:
        raise ValueError(message)


def identity(path):
    info = path.stat()
    return dict(bytes=info.st_size, allocated_bytes=info.st_blocks * 512,
                mode=stat.S_IMODE(info.st_mode), sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def utf8_consumer(rows, boolean=False):
    lines = ['#include "vive_entry.h"', '#include <string.h>', '#include <stdio.h>',
             '#define CHECK(x) do {if (!(x)) {fprintf(stderr,"check failed at line %d\\n",__LINE__); return 1;}} while(0)', 'int main(void) {']
    for row in rows:
        data = bytes.fromhex(row['data'])
        backing = ','.join(map(str, b'\xa5' + data + b'\x5a'))
        inputs = ','.join(map(str, [len(data), *row.get('inputs', [])]))
        expected = row['words']
        if boolean:
            expected = [int(expected[0] == 0)]
        lines += ['{', f'unsigned char data[]={{{backing}}}, before[sizeof data];',
                  'memcpy(before,data,sizeof data);', f'struct vive_entry_result r=vive_entry(data+1,{inputs});',
                  f'CHECK(r.ok=={int(expected is not None)});', 'CHECK(memcmp(data,before,sizeof data)==0);']
        if expected is not None:
            lines += [f'CHECK(r.out_v{i}==UINT64_C({value}));' for i, value in enumerate(expected)]
        prefix = json.dumps(dict(id=row['id'], ok=expected is not None, backing_unchanged=True))[:-1]
        if expected is None:
            lines += [f'puts({json.dumps(prefix + "}")});']
        else:
            fmt = prefix + ',"words":[' + ','.join(['%llu'] * len(expected)) + ']}\n'
            values = ','.join(f'(unsigned long long)r.out_v{i}' for i in range(len(expected)))
            lines += [f'printf({json.dumps(fmt)},{values});']
        lines += ['}']
    return '\n'.join([*lines, 'return 0;', '}']) + '\n'


DRIVER = '''import hashlib,json,os,pathlib,subprocess,sys
sys.path.insert(0,sys.argv[1])
from surface.tools.cli import main
from surface.tools import native_library
config=json.loads(pathlib.Path(sys.argv[2]).read_text())
def record(row):
    with open(config['log'],'a') as stream:stream.write(json.dumps(row)+'\\n')
def command(args,*,timeout=60,env=None):
    args=list(map(str,args));mode=config['mode']
    mutate=(mode=='provider-ABA' and 'export-many' in args) or (mode!='provider-ABA' and '-shared' in args)
    target=pathlib.Path(config['target']);before=target.read_bytes() if mutate else None
    if mutate:
        old,new=(b'set out 11',b'set out 91') if mode.startswith('provider') else (b'return value;',b'return 0;')
        if old not in before:raise RuntimeError('mutation sentinel missing')
        target.write_bytes(before.replace(old,new))
        record(dict(event='mutated',mode=mode,target=str(target),before=hashlib.sha256(before).hexdigest(),during=hashlib.sha256(target.read_bytes()).hexdigest(),argv=args))
    try:
        result=subprocess.run(args,cwd=native_library.CORE,capture_output=True,text=True,timeout=timeout,env=env)
        record(dict(argv=args,cwd=str(native_library.CORE),exit=result.returncode,stdout=result.stdout,stderr=result.stderr))
        if result.returncode:raise RuntimeError(f'tool failed ({result.returncode}): {args[0]}\\n{result.stderr[-3000:]}')
        return result.stdout
    finally:
        if mutate and mode.endswith('ABA'):
            target.write_bytes(before)
            record(dict(event='restored',mode=mode,sha256=hashlib.sha256(target.read_bytes()).hexdigest()))
native_library.command=command
sys.exit(main(sys.argv[3:]))
'''
CC_RECORDER = '''#!/usr/bin/env python3
import json,os,subprocess,sys
args=[os.environ['VIVE_REAL_CC'],*sys.argv[1:]]
r=subprocess.run(args,capture_output=True,text=True)
with open(os.environ['VIVE_CC_LOG'],'a') as stream:stream.write(json.dumps(dict(argv=args,cwd=os.getcwd(),exit=r.returncode,stdout=r.stdout,stderr=r.stderr))+'\\n')
sys.stdout.write(r.stdout);sys.stderr.write(r.stderr);sys.exit(r.returncode)
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    def git(*argv):
        return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()
    head = git('rev-parse', 'HEAD')
    require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    cc, readelf = shutil.which(args.cc), shutil.which('readelf')
    require(cc is not None and args.lake.is_absolute(), 'require C compiler and absolute pinned Lake')
    utf8_cases = ROOT / 'surface/tests/libraries/utf8/CASES.json'
    control403 = HERE.parent / 'library'
    frozen = [('b3f1579bb', p) for p in [HERE / 'CONTRACT.md', HERE / 'CASES.json', HERE / 'consumer.c', *sorted((HERE / 'provider').glob('*.vive'))]]
    frozen += [('edbe6f2b9', HERE / 'source.vive'), ('133cc812d', HERE / 'utf8.vive'), ('133cc812d', HERE / 'ADDITIONS.json'), ('1e1b1e4b9', utf8_cases)]
    frozen += [('61835b376', control403 / ('scalar' + ext)) for ext in ('.vive', '.c')]
    for revision, path in frozen:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'fixture differs: {path}')
    guarded = compiler_paths(ROOT)
    guarded += [ROOT / p for p in git('ls-files', 'surface/tools').splitlines()
                if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in frozen] + list((ROOT / 'core/runtime').glob('*.h'))
    guarded += [Path(__file__), ROOT / 'surface/vive', ROOT / 'surface/std/utf8.vive', HERE / 'CORRECTIONS.md', ROOT / 'LICENSE', ROOT / 'NOTICE']
    identities = {str(p.relative_to(ROOT)): identity(p) for p in sorted(set(guarded))}
    tools = {n: ROOT / 'core/.lake/build/bin' / n for n in ('surfaceCompiler', 'vive', 'nativeC', 'declarations')}
    tools.update(cc=Path(cc), lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    if readelf:
        tools['readelf'] = Path(readelf)
    tool_ids = {name: dict(path=str(path), **identity(path)) for name, path in tools.items()}
    require(not git('status', '--porcelain', '--', *identities), 'guarded sources must be committed and clean')
    report = dict(status='running', revision=head, inputs=identities, tools=tool_ids, commands=[], bundles=[], controls=[], providers=[], retired_binaries=[],
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in frozen], core_tool_build_provenance='UNKNOWN: exact prebuilt executable hashes only',
        reuse='Four original word literals reused across profiles/controls; UTF8 33 validation+6 window+33 Bool histories reused in each call mode. No new UTF8 holdouts.',
        reused_unit_controls='stage missing/extra/outside/changed closure controls remain the six helper unit methods; no independent runtime claim',
        limits='Generated headers and actual C assertions; no new ABI, native theorem, performance/deployment/whole-agent claim. Original prototype failure/correction remains CORRECTIONS.md.')
    def save():
        (out / 'report.tmp').write_text(json.dumps(report, indent=2) + '\n')
        (out / 'report.tmp').replace(out / 'report.json')
    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
        require(all(identity(ROOT / p) == value for p, value in identities.items()), 'guarded source changed')
        require(all(identity(tools[n]) == {k: v for k, v in value.items() if k != 'path'} for n, value in tool_ids.items()), 'tool changed')
    def run(argv, expected=(0,), env=None):
        guard()
        argv = list(map(str, argv))
        try:
            result = subprocess.run(argv, cwd=ROOT, env=env, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(argv=argv, outcome='timeout', stdout=repr(error.stdout), stderr=repr(error.stderr))); save()
            raise
        report['commands'].append(dict(argv=argv, cwd=str(ROOT), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
        require(result.returncode in expected, f'unexpected exit {result.returncode}: {result.stderr}')
        guard()
        return result
    driver, recorder = out / 'mutation-driver.py', out / 'cc-recorder.py'
    driver.write_text(DRIVER); recorder.write_text(CC_RECORDER); recorder.chmod(0o755)
    report['generated_drivers'] = {p.name: identity(p) for p in (driver, recorder)}
    environment = dict(os.environ, CC=str(recorder), VIVE_REAL_CC=cc, VIVE_CC_LOG=str(out / 'cc-commands.jsonl'))
    def project(name):
        base = out / name
        base.mkdir()
        shutil.copy2(HERE / 'source.vive', base / 'source.vive')
        shutil.copytree(HERE / 'provider', base / 'provider')
        return base
    def build(source, provider, destination, entry='run', calls='inline', opt='2', expected=(0,), prefix=None, extra=()):
        argv = ['build-lib', source, '--entry', entry, '--output', destination, '--calls', calls, '--opt', opt, *extra]
        if provider:
            argv += ['--core-library', provider, '--core-query', 'compiled', '--lake', args.lake]
        return run([*(prefix or [ROOT / 'surface/vive']), *argv], expected, environment)
    def consume(destination, caller, label, count, expected_provider=True):
        binary = out / (label + '-consumer')
        run([cc, '-std=c11', '-O2', '-I', destination, caller, '-L', destination, '-lvive', '-Wl,-rpath,' + str(destination), '-o', binary])
        result = run([binary])
        manifest = json.loads((destination / 'manifest.json').read_text())
        require(manifest['status'] == 'built-native-library' and bool(manifest.get('provider')) == expected_provider, 'incorrect manifest')
        require(set(manifest['files']) == {p.name for p in destination.iterdir()} - {'manifest.json'}, 'manifest membership mismatch')
        for name, info in manifest['files'].items():
            require(all(identity(destination / name)[key] == info[key] for key in ('bytes', 'sha256')), 'artifact mismatch')
        report['bundles'].append(dict(name=label, asserted_calls=count, assertion_exit=0, stdout=result.stdout, manifest=manifest,
            files={p.name: identity(p) for p in destination.iterdir()}, consumer=identity(binary)))
        if readelf:
            run([readelf, '-d', destination / 'libvive.so']); run([readelf, '-d', binary])
        save()
    save()
    try:
        for provider in (HERE / 'provider/root.vive', ROOT / 'core/std/utf8.vive'):
            envelope = json.loads(run([tools['declarations'], '--snapshot', provider]).stdout)
            snapshot = decode(provider, envelope)
            for name, _ in snapshot.sources:
                relative = str(Path(name).relative_to(ROOT))
                require(not git('status', '--porcelain', '--', relative), 'provider input dirty')
                identities[relative] = identity(Path(name))
            report['providers'].append(dict(entry=snapshot.entry, revision=snapshot.revision, sources=[n for n, _ in snapshot.sources]))
        for name in identities:
            target = out / 'captured' / name; target.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, target)
        run([cc, '--version'])
        for calls in ('inline', 'shared'):
            for opt in ('2', 's'):
                label = f'word-{calls}-O{opt}'; destination = out / label
                build(HERE / 'source.vive', HERE / 'provider/root.vive', destination, calls=calls, opt=opt)
                consume(destination, HERE / 'consumer.c', label, 4)
        utf = out / 'utf8-project'; (utf / 'std').mkdir(parents=True)
        shutil.copy2(HERE / 'utf8.vive', utf / 'source.vive'); shutil.copy2(ROOT / 'surface/std/utf8.vive', utf / 'std/utf8.vive')
        cases = json.loads(utf8_cases.read_text())
        require(len(cases['validation']) == 33 and len(cases['windows']) == 6, 'require original UTF8 cohorts')
        for calls in ('inline', 'shared'):
            for entry, rows in [('validate', cases['validation']), ('window', cases['windows']), ('valid', cases['validation'])]:
                label = f'utf8-{entry}-{calls}'; destination = out / label; caller = out / (label + '.c')
                caller.write_text(utf8_consumer(rows, entry == 'valid'))
                build(utf / 'source.vive', ROOT / 'core/std/utf8.vive', destination, entry=entry, calls=calls)
                consume(destination, caller, label, len(rows))
        for mode in ('provider-ABA', 'source-ABA', 'source-stale', 'provider-stale'):
            base = project(mode); source, provider = base / 'source.vive', base / 'provider/root.vive'
            target = base / 'provider/left.vive' if mode.startswith('provider') else source
            before = identity(target); config = base / 'config.json'; log = base / 'commands.jsonl'
            config.write_text(json.dumps(dict(mode=mode, target=str(target), log=str(log))))
            destination = out / (mode + '-bundle')
            result = build(source, provider, destination, expected=(0,) if mode.endswith('ABA') else (2,), prefix=[sys.executable, '-B', driver, ROOT, config])
            events = [json.loads(line) for line in log.read_text().splitlines()]
            require(any(e.get('event') == 'mutated' for e in events), 'mutation hook did not run')
            if mode.endswith('ABA'):
                require(identity(target) == before and any(e.get('event') == 'restored' for e in events), 'ABA not restored')
                consume(destination, HERE / 'consumer.c', mode, 4)
            else:
                require(not destination.exists() and 'S_STALE' in result.stderr and identity(target) != before, 'staleness not refused')
            report['controls'].append(dict(mode=mode, before=before, after=identity(target), events=events, exit=result.returncode)); save()
        for mode in ('private-sibling', 'absolute-import', 'symlink-import'):
            base = project(mode); source, provider = base / 'source.vive', base / 'provider/root.vive'
            text = provider.read_text()
            if mode == 'private-sibling': text = text.replace('call left a', 'call piece a')
            elif mode == 'absolute-import': text = text.replace('import left.vive', 'import ' + str(base / 'provider/left.vive'))
            else:
                (base / 'provider/alias.vive').symlink_to('left.vive'); text = text.replace('import left.vive', 'import alias.vive')
            provider.write_text(text); destination = out / (mode + '-bundle')
            result = build(source, provider, destination, expected=(2, 3))
            marker = {'private-sibling': 'private', 'absolute-import': 'relative .vive import', 'symlink-import': 'cannot load'}[mode]
            require(not destination.exists() and marker in result.stderr, f'{mode} refusal missing')
            report['controls'].append(dict(mode=mode, exit=result.returncode, completed_bundle=False, diagnostic=result.stderr)); save()
        destination = out / 'source-only-403'
        build(control403 / 'scalar.vive', None, destination)
        consume(destination, control403 / 'scalar.c', 'source-only-403', 3, expected_provider=False)
        destination = out / 'unprefixed-403'
        result = build(control403 / 'scalar.vive', None, destination, expected=(3,), extra=['--export-name', 'citrus'])
        require(not destination.exists() and 'vive_' in result.stderr, 'namespace refusal missing')
        report['controls'].append(dict(mode='unprefixed-403', exit=result.returncode, completed_bundle=False))
        guard(); report.update(status='passed', word_matrix_bundles=4, utf8_bundles=6, reused_utf8_asserted_calls=144, word_matrix_asserted_calls=16)
    except BaseException as error:
        report.update(status='failed', error=repr(error)); raise
    finally:
        for path in sorted(out.rglob('*')):
            if path.is_file() and not path.is_symlink():
                with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
                if elf:
                    report['retired_binaries'].append(dict(path=str(path.relative_to(out)), **identity(path))); path.unlink()
        log = out / 'cc-commands.jsonl'
        report['compiler_commands'] = [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []
        report['retired_logical_bytes'] = sum(row['bytes'] for row in report['retired_binaries'])
        report['retired_allocated_bytes'] = sum(row['allocated_bytes'] for row in report['retired_binaries']); save()
    print('PASS: provider word/UTF8 bundles, explicit reused histories, staging and freshness controls')
    return 0


if __name__ == '__main__':
    try:
        code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        # The caller also receives the real process status; retain a simple sidecar.
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir():
            (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        sys.exit(code)
