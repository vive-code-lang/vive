"""Qualify build-lib using frozen C assertions, without rebuilding Core."""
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
FREEZE = '61835b376'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def identity(path):
    info = path.stat()
    return dict(bytes=info.st_size, allocated_bytes=info.st_blocks * 512,
                mode=stat.S_IMODE(info.st_mode), sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--revision', required=True, help='authorized stable HEAD')
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv):
        return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()

    head = git('rev-parse', 'HEAD')
    require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    cc = shutil.which(args.cc)
    require(cc is not None, 'C compiler unavailable')
    cases = json.loads((HERE / 'CASES.json').read_text())
    require(len(cases['positive']) == 5 and sum(map(len, cases['positive'].values())) == 14,
            'require the original five fixtures and fourteen calls')
    frozen = [HERE / name for name in ('CONTRACT.md', 'CASES.json')]
    frozen += [HERE / (name + ext) for name in cases['positive'] for ext in ('.vive', '.c')]
    for path in frozen:
        original = subprocess.check_output(['git', 'show', f'{FREEZE}:{path.relative_to(ROOT)}'], cwd=ROOT)
        require(path.read_bytes() == original, f'frozen fixture changed: {path}')
    mutable = ROOT / 'surface/tests/records/byte-roots/source.vive'
    records = ROOT / 'surface/tests/records/public/shapes.vive'
    provider = ROOT / 'surface/tests/interfaces/provider.vive'
    guarded = [ROOT / name for name in git('ls-files', 'surface/compiler', 'surface/tools').splitlines()
               if Path(name).suffix == '.py']
    guarded += list((ROOT / 'core/runtime').glob('*.h'))
    guarded += frozen + [Path(__file__), ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE',
                         mutable, records, provider]
    guarded = sorted(set(guarded))
    require(not git('status', '--porcelain', '--', *guarded), 'guarded inputs must be committed and clean')
    identities = {str(path.relative_to(ROOT)): identity(path) for path in guarded}
    tools = {name: ROOT / 'core/.lake/build/bin' / name for name in ('vive', 'nativeC')}
    tools.update(cc=Path(cc), python=Path(sys.executable).resolve())
    readelf = shutil.which('readelf')
    if readelf:
        tools['readelf'] = Path(readelf)
    tool_ids = {name: dict(path=str(path), **identity(path)) for name, path in tools.items()}
    report = dict(status='running', revision=head, fixture_freeze=FREEZE, inputs=identities,
        tools=tool_ids, core_tool_build_provenance='UNKNOWN: prebuilt binaries; exact hashes only',
        commands=[], bundles=[], refusals=[], retired_binaries=[],
        limits='14 manually checked frozen C calls reused per inline/shared x O2/Os profile; '
               'explicit vive_citrus reuses scalar calls. Exit zero proves C assertions; individual values '
               'are not logged. No new holdouts, native theorem, performance or whole-agent claim.')

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(report, indent=2) + '\n')
        temporary.replace(out / 'report.json')

    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed during qualification')
        require(all(identity(ROOT / name) == value for name, value in identities.items()), 'guarded input changed')
        require(all(identity(tools[name]) == {k: v for k, v in value.items() if k != 'path'}
                    for name, value in tool_ids.items()), 'execution tool changed')

    def run(argv, *, env=None, expected=0):
        guard()
        argv = list(map(str, argv))
        try:
            result = subprocess.run(argv, cwd=ROOT, env=env, capture_output=True, text=True, timeout=300)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(argv=argv, cwd=str(ROOT), outcome='timeout',
                stdout=repr(error.stdout), stderr=repr(error.stderr)))
            save()
            raise
        report['commands'].append(dict(argv=argv, cwd=str(ROOT), exit=result.returncode,
                                      stdout=result.stdout, stderr=result.stderr))
        save()
        require(result.returncode == expected, f'expected exit {expected}, got {result.returncode}: {result.stderr}')
        guard()
        return result

    wrapper = out / 'cc-recorder.py'
    wrapper.write_text('''#!/usr/bin/env python3
import json, os, pathlib, subprocess, sys
mode = os.environ.get('VIVE_CC_MODE', 'real')
argv = [os.environ['VIVE_REAL_CC'], *sys.argv[1:]]
if mode == 'real':
    result = subprocess.run(argv, capture_output=True, text=True)
    code, stdout, stderr = result.returncode, result.stdout, result.stderr
elif mode == 'fail':
    code, stdout, stderr = 7, '', 'intentional C compiler failure 7\\n'
else:
    pathlib.Path(sys.argv[sys.argv.index('-o')+1]).write_bytes(b'placeholder')
    path = pathlib.Path(os.environ['VIVE_STALE_SOURCE'])
    path.write_bytes(path.read_bytes() + b'\\n')
    code, stdout, stderr = 0, '', ''
with open(os.environ['VIVE_CC_LOG'], 'a') as stream:
    stream.write(json.dumps(dict(mode=mode, argv=argv, cwd=os.getcwd(), exit=code, stdout=stdout, stderr=stderr))+'\\n')
sys.stdout.write(stdout)
sys.stderr.write(stderr)
sys.exit(code)
''')
    wrapper.chmod(0o755)
    environment = dict(os.environ, CC=str(wrapper), VIVE_REAL_CC=cc, VIVE_CC_LOG=str(out / 'cc-commands.jsonl'))
    report['cc_recorder'] = dict(path=str(wrapper), **identity(wrapper))

    def build(source, destination, *, entry='run', calls='inline', opt='2', symbol=None, extra=(), env=None, expected=0):
        argv = [ROOT / 'surface/vive', 'build-lib', source, '--entry', entry, '--output', destination,
                '--calls', calls, '--opt', opt, *extra]
        if symbol:
            argv += ['--export-name', symbol]
        return run(argv, env=env or environment, expected=expected)

    def snapshot(path):
        if path.is_symlink():
            return dict(symlink=os.readlink(path), mode=stat.S_IMODE(path.lstat().st_mode),
                        target=snapshot(path.resolve()) if path.exists() else None)
        if path.is_dir():
            return dict(directory=stat.S_IMODE(path.stat().st_mode),
                        files={p.name: snapshot(p) for p in sorted(path.iterdir())})
        return identity(path)

    save()
    try:
        for path in guarded:
            target = out / 'captured' / path.relative_to(ROOT)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, target)
        run([cc, '--version'])
        for calls in ('inline', 'shared'):
            for opt in ('2', 's'):
                for name in cases['positive']:
                    destination = out / f'{name}-{calls}-O{opt}'
                    build(HERE / (name + '.vive'), destination, calls=calls, opt=opt)
                    consumer = out / (destination.name + '-consumer')
                    run([cc, '-std=c11', '-O2', '-I', destination, HERE / (name + '.c'),
                         '-L', destination, '-lvive', '-Wl,-rpath,' + str(destination), '-o', consumer])
                    run([consumer])
                    manifest = json.loads((destination / 'manifest.json').read_text())
                    require(manifest['status'] == 'built-native-library' and manifest['calls'] == calls
                            and manifest['optimization'] == opt and manifest['symbol'] == 'vive_entry', 'wrong bundle manifest')
                    require(set(manifest['files']) == {p.name for p in destination.iterdir()} - {'manifest.json'},
                            'manifest inventory differs from actual bundle')
                    for filename, value in manifest['files'].items():
                        actual = identity(destination / filename)
                        require(all(actual[key] == value[key] for key in ('bytes', 'sha256')), 'manifest digest mismatch')
                    report['bundles'].append(dict(name=destination.name, calls=len(cases['positive'][name]),
                        manifest=manifest, files={p.name: identity(p) for p in destination.iterdir()},
                        consumer=identity(consumer), assertion_exit=0))
                    if readelf:
                        run([readelf, '-d', destination / 'libvive.so'])
                        run([readelf, '-d', consumer])
                    save()
        destination = out / 'scalar-vive-citrus'
        build(HERE / 'scalar.vive', destination, symbol='vive_citrus')
        consumer = out / 'vive-citrus-consumer'
        run([cc, '-std=c11', '-O2', '-I', destination, '-DVIVE_HEADER="vive_citrus.h"', '-DVIVE_FN=vive_citrus',
             '-DVIVE_RESULT=vive_citrus_result', HERE / 'scalar.c', '-L', destination, '-lvive',
             '-Wl,-rpath,' + str(destination), '-o', consumer])
        run([consumer])
        report['explicit_symbol'] = dict(symbol='vive_citrus', reused_scalar_calls=3, assertion_exit=0,
            files={p.name: identity(p) for p in destination.iterdir()}, consumer=identity(consumer))
        if readelf:
            run([readelf, '-d', destination / 'libvive.so'])
            run([readelf, '-d', consumer])
        report['symbol_correction'] = dict(frozen_requested_symbol='citrus', adopted_symbol='vive_citrus',
            reason='Existing Core export namespace requires an ASCII C identifier starting vive_; Core is unchanged',
            original_failure_preserved='/tmp/vive-native-library-runtime-403/report.json',
            frozen_fixtures_unchanged=True, numerical_expectations_unchanged=True)
        negatives = out / 'negative'
        negatives.mkdir()
        for kind in ('file', 'emptydir', 'nonemptydir', 'symlink', 'danglinglink'):
            target = negatives / kind
            if kind == 'file':
                target.write_text('preserve me\n')
            elif kind.endswith('dir'):
                target.mkdir()
                if kind == 'nonemptydir':
                    (target / 'keep').write_text('preserve me\n')
            else:
                target.symlink_to(negatives / ('file' if kind == 'symlink' else 'missing'))
            before = snapshot(target)
            build(HERE / 'scalar.vive', target, expected=3)
            require(snapshot(target) == before, f'existing {kind} changed')
            report['refusals'].append(dict(kind=kind, unchanged=True, before=before))
        for mode in ('fail', 'stale'):
            source = negatives / (mode + '.vive')
            shutil.copy2(HERE / 'scalar.vive', source)
            before = identity(source)
            target = negatives / (mode + '-bundle')
            result = build(source, target, env=dict(environment, VIVE_CC_MODE=mode, VIVE_STALE_SOURCE=str(source)),
                           expected=3 if mode == 'fail' else 2)
            require(not target.exists(), f'{mode} published output')
            if mode == 'stale':
                require('S_STALE' in result.stderr and identity(source) != before, 'stale source was not detected')
            else:
                require('intentional C compiler failure 7' in result.stderr, 'missing actual compiler failure')
            report['refusals'].append(dict(kind=mode, completed_bundle=False, source_before=before, source_after=identity(source)))
        for name, source, entry, extra, expected in [
            ('unprefixed-citrus', HERE / 'scalar.vive', 'run', ['--export-name', 'citrus'], 3),
            ('inputs', HERE / 'scalar.vive', 'run', ['--inputs', '[1]'], 3),
            ('mutable', mutable, 'snapshot', [], 2),
            ('public-record', records, 'make', [], 2),
            ('provider', HERE / 'scalar.vive', 'run', ['--core-library', provider], 3)]:
            target = negatives / (name + '-bundle')
            result = build(source, target, entry=entry, extra=extra, expected=expected)
            require(not target.exists(), f'{name} published output')
            report['refusals'].append(dict(kind=name, completed_bundle=False, diagnostic=result.stderr))
        guard()
        report.update(status='passed', matrix_bundles=20, matrix_reused_asserted_calls=56,
                      explicit_symbol_reused_calls=3, readelf_available=bool(readelf))
    except BaseException as error:
        report.update(status='failed', error=repr(error))
        raise
    finally:
        # subprocess.run has waited for every compiler and consumer before retirement.
        for path in sorted(out.rglob('*')):
            if path.is_file() and not path.is_symlink():
                with path.open('rb') as stream:
                    elf = stream.read(4) == b'\x7fELF'
                if elf:
                    report['retired_binaries'].append(dict(path=str(path.relative_to(out)), **identity(path)))
                    path.unlink()
        log = out / 'cc-commands.jsonl'
        report['compiler_commands'] = [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []
        report['retired_logical_bytes'] = sum(row['bytes'] for row in report['retired_binaries'])
        report['retired_allocated_bytes'] = sum(row['allocated_bytes'] for row in report['retired_binaries'])
        save()
    print('PASS: 20 native bundles; 14 frozen C calls reused per profile; vive_citrus and publication failures checked')
    return 0


if __name__ == '__main__':
    sys.exit(main())
