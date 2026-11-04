#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""UNEXECUTED replay proposal, authored after the historical experiments.

Relocatable paths; Linux shared-library control; Python standard library only.
No Cargo, installs, network, source edits, or overwriting historical receipts.
"""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import sys
import tempfile

PACKET = Path(__file__).resolve().parent
SOURCE_NAMES = (
    'semantics.rs', 'observer.c', 'round1_pinned_handles.rs',
    'dep.rs', 'client.rs', 'dep_loop.rs', 'client_loop.rs',
    'boundary.c', 'boundary_client.c', 'move.cpp',
    'invalid_move.rs', 'invalid_pin.rs', 'invalid_return.rs',
)


def active_users(directory):
    """Conservative check before deleting this run's own completed binaries."""
    needle = str(directory.resolve())
    users = []
    for proc in Path('/proc').iterdir():
        if not proc.name.isdigit():
            continue
        hits = []
        for entry in ('exe', 'cwd'):
            try:
                target = os.readlink(proc / entry)
                if needle in target:
                    hits.append(target)
            except OSError:
                pass
        try:
            hits += [line for line in (proc / 'maps').read_text().splitlines() if needle in line]
        except OSError:
            pass
        try:
            for fd in (proc / 'fd').iterdir():
                try:
                    target = os.readlink(fd)
                    if needle in target:
                        hits.append(target)
                except OSError:
                    pass
        except OSError:
            pass
        if hits:
            users.append({'pid': proc.name, 'references': hits})
    return users


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output-parent', type=Path, required=True,
                    help='Existing directory outside the packet; a unique run directory is created inside it')
    ap.add_argument('--rustc', default='rustc', help='Installed executable path/name, not a shell command')
    ap.add_argument('--cc', default='clang-18', help='Installed Clang executable; C++ uses --driver-mode=g++')
    ap.add_argument('--objdump', default='objdump')
    ap.add_argument('--nm', default='nm')
    ap.add_argument('--timeout', type=float, default=120.0, help='Per-command seconds, including compilation')
    ap.add_argument('--allow-toolchain-drift', action='store_true')
    ap.add_argument('--keep-builds', action='store_true', help='Retain this run\'s binaries for an explicit reviewer')
    args = ap.parse_args()
    parent = args.output_parent.resolve(strict=True)
    if not parent.is_dir() or parent == PACKET or PACKET in parent.parents:
        ap.error('output parent must be an existing directory outside this packet')
    if args.timeout <= 0:
        ap.error('timeout must be positive')
    runroot = Path(tempfile.mkdtemp(prefix='vive-object-model-', dir=parent))
    build = runroot / 'build'
    logs = runroot / 'receipts'
    ir = runroot / 'ir'
    inputs = runroot / 'inputs'
    status = {'kind': 'new replay, not historical evidence', 'status': 'running',
              'phase': 'startup', 'run_directory': str(runroot)}
    environment_overrides = {'LC_ALL': 'C', 'RUSTUP_AUTO_INSTALL': '0'}
    env = dict(os.environ, **environment_overrides)

    def command(name, argv, stdout_expected=None, reject_code=None, compress_stdout=False):
        argv = [str(a) for a in argv]
        record = {'argv': argv, 'cwd': str(runroot), 'timeout_seconds': args.timeout,
                  'environment_overrides': environment_overrides,
                  'input_manifest': '../INPUTS.json',
                  'input_manifest_sha256': status['input_manifest_sha256']}
        process = None

        def terminate_group():
            # The child owns a fresh session, including children inheriting its pipes.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass  # The entire process group may already have exited.

        try:
            process = subprocess.Popen(argv, cwd=runroot, env=env, text=True, errors='replace',
                                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
            interruption = None
            try:
                stdout, stderr = process.communicate(timeout=args.timeout)
            except subprocess.TimeoutExpired:
                terminate_group()
                stdout, stderr = process.communicate()
                record['timed_out'] = True
            except BaseException as error:
                interruption = error
                record['interrupted'] = True
                terminate_group()
                # communicate() retains its accumulated pipe data across a retry.
                # Archive that data below before re-raising the interruption.
                stdout, stderr = process.communicate()
            record.update(returncode=process.returncode, stderr=stderr)
            if compress_stdout:
                artifact = name + '.stdout.txt.gz'
                (logs / artifact).write_bytes(gzip.compress(stdout.encode(), mtime=0))
                record.update(stdout_artifact=artifact, stdout_sha256=hashlib.sha256(stdout.encode()).hexdigest())
            else:
                record['stdout'] = stdout
            if interruption is not None:
                raise interruption
            passed = not record.get('timed_out', False)
            if reject_code is not None:
                passed &= process.returncode == 1 and f'error[{reject_code}]' in stderr
                record['expected_rejection_code'] = reject_code
            else:
                passed &= process.returncode == 0
            if stdout_expected is not None:
                passed &= stdout == stdout_expected
                record['expected_stdout'] = stdout_expected
            record['passed'] = bool(passed)
        except BaseException as error:
            record.update(passed=False, exception=repr(error))
            (logs / (name + '.json')).write_text(json.dumps(record, indent=2) + '\n')
            raise
        (logs / (name + '.json')).write_text(json.dumps(record, indent=2) + '\n')
        if not passed:
            raise RuntimeError(f'{name} failed; command, output and failure preserved')
        return stdout

    def inspect(name, binary):
        # One compressed full stdout per tool; no duplicated multi-MB JSON payload.
        command(name + '.objdump', [objdump, '-drwC', binary], compress_stdout=True)
        command(name + '.nm', [nm, '-S', '--size-sort', binary], compress_stdout=True)

    def run(name, binary, expectation):
        command(name, [binary], stdout_expected=expected['stdout'][expectation])

    try:
        # Failures after obtaining this fresh writable directory belong in STATUS,
        # including input parsing, directory setup, missing tools and failed spawn.
        (runroot / 'STATUS.json').write_text(json.dumps(status, indent=2) + '\n')
        print(f'Fresh replay output: {runroot}', flush=True)
        for directory in (build, logs, ir, inputs):
            directory.mkdir()
        input_records = []
        for relative in [*(Path('src') / name for name in SOURCE_NAMES),
                         Path('expected/replay.json'), Path('replay.py')]:
            data = (PACKET / relative).read_bytes()
            archived = inputs / relative
            archived.parent.mkdir(parents=True, exist_ok=True)
            archived.write_bytes(data)
            input_records.append({'packet_path': relative.as_posix(),
                                  'snapshot_path': archived.relative_to(runroot).as_posix(),
                                  'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()})
        manifest = {'kind': 'exact startup input snapshots for this new replay',
                    'runner_snapshot': 'runner text archived for provenance; not re-executed',
                    'files': input_records}
        manifest_bytes = (json.dumps(manifest, indent=2) + '\n').encode()
        (runroot / 'INPUTS.json').write_bytes(manifest_bytes)
        status.update(input_manifest='INPUTS.json',
                      input_manifest_sha256=hashlib.sha256(manifest_bytes).hexdigest(),
                      environment_overrides=environment_overrides)
        # Compile and read expectations only from the archived bytes, so subsequent
        # packet edits cannot silently change this run's inputs.
        src = inputs / 'src'
        expected = json.loads((inputs / 'expected/replay.json').read_text())
        status['phase'] = 'toolchain preflight'
        if platform.system() != 'Linux':
            raise RuntimeError('The retained shared-library control is Linux/ELF; other OS profiles are unqualified')
        resolved = {key: shutil.which(getattr(args, key)) for key in ('rustc', 'cc', 'objdump', 'nm')}
        if any(value is None for value in resolved.values()):
            raise RuntimeError(f'Missing installed tools: {resolved}; this runner never installs tools')
        rustc, cc, objdump, nm = (resolved[key] for key in ('rustc', 'cc', 'objdump', 'nm'))
        rust_version = command('rustc-version', [rustc, '--version', '--verbose'])
        cc_version = command('clang-version', [cc, '--version'])
        command('objdump-version', [objdump, '--version'])
        command('nm-version', [nm, '--version'])
        if not args.allow_toolchain_drift:
            if ('commit-hash: 17067e9ac6d7ecb70e50f92c1944e545188d2359' not in rust_version
                    or 'LLVM version: 20.1.1' not in rust_version
                    or 'host: x86_64-unknown-linux-gnu' not in rust_version
                    or 'clang version 18.1.8' not in cc_version
                    or 'Target: x86_64-pc-linux-gnu' not in cc_version):
                raise RuntimeError('Toolchain differs from historical pins; explicitly allow drift for a new comparison')
        status['phase'] = 'compile and functional checks'
        command('observer-compile', [cc, '-O3', '-c', src / 'observer.c', '-o', build / 'observer.o'])
        for level in ('0', '3'):
            name = 'semantics.O' + level
            binary = build / name
            command(name + '.compile', [rustc, '--edition=2021', src / 'semantics.rs', '-C', 'opt-level=' + level,
                                       '-C', 'panic=abort', '-C', 'link-arg=' + str(build / 'observer.o'), '-o', binary])
            run(name + '.run', binary, 'semantics')
            inspect(name, binary)
        command('semantics.ir', [rustc, '--edition=2021', src / 'semantics.rs', '-C', 'opt-level=3',
                                 '-C', 'panic=abort', '--emit=llvm-ir', '-o', ir / 'semantics.O3.ll'])
        for name, code in expected['rejections'].items():
            command(name, [rustc, '--edition=2021', src / (name + '.rs'), '-o', build / name], reject_code=code)
        for label, opt, lto in [('O0-none', '0', 'off'), ('O3-none', '3', 'off'),
                                ('O3-thin', '3', 'thin'), ('O3-fat', '3', 'fat')]:
            directory = build / label
            directory.mkdir()
            command(label + '.dep', [rustc, '--edition=2021', '--crate-name', 'dep', src / 'dep.rs',
                                     '-C', 'opt-level=' + opt, '-C', 'codegen-units=1', '-C', 'embed-bitcode=yes',
                                     '-C', 'panic=abort', '--out-dir', directory])
            command(label + '.client', [rustc, '--edition=2021', src / 'client.rs', '--extern',
                                        'dep=' + str(directory / 'libdep.rlib'), '-C', 'opt-level=' + opt,
                                        '-C', 'codegen-units=1', '-C', 'lto=' + lto, '-C', 'panic=abort',
                                        '-o', directory / 'client'])
            run(label + '.run', directory / 'client', 'cross-crate')
            inspect(label, directory / 'client')
        for lto, label in [('off', 'loop-none'), ('thin', 'loop-thin'), ('fat', 'loop-fat')]:
            directory = build / label
            directory.mkdir()
            command(label + '.dep', [rustc, '--edition=2021', '--crate-name', 'dep_loop', src / 'dep_loop.rs',
                                     '-C', 'opt-level=3', '-C', 'codegen-units=1', '-C', 'embed-bitcode=yes',
                                     '-C', 'panic=abort', '--out-dir', directory])
            command(label + '.client', [rustc, '--edition=2021', src / 'client_loop.rs', '--extern',
                                        'dep_loop=' + str(directory / 'libdep_loop.rlib'), '-C', 'opt-level=3',
                                        '-C', 'codegen-units=1', '-C', 'lto=' + lto, '-C', 'panic=abort',
                                        '-o', directory / 'client'])
            run(label + '.run', directory / 'client', 'loop')
            inspect(label, directory / 'client')
        command('boundary.compile', [cc, '-O3', '-std=c11', '-fPIC', '-shared', src / 'boundary.c',
                                     '-o', build / 'libboundary.so'])
        command('boundary.client', [cc, '-O3', '-std=c11', src / 'boundary_client.c', '-L' + str(build),
                                    '-lboundary', '-Wl,-rpath,' + str(build), '-o', build / 'boundary-client'])
        run('boundary.run', build / 'boundary-client', 'boundary')
        inspect('boundary', build / 'libboundary.so')
        inspect('boundary-client', build / 'boundary-client')
        command('boundary.ir', [cc, '-O3', '-std=c11', '-fPIC', '-S', '-emit-llvm', src / 'boundary.c',
                                '-o', ir / 'boundary.O3.ll'])
        command('cpp.compile', [cc, '--driver-mode=g++', '-O3', '-std=c++20', src / 'move.cpp', '-o', build / 'cpp-move'])
        run('cpp.run', build / 'cpp-move', 'cpp')
        for level in ('0', '3'):
            name = 'round1-pinned.O' + level
            command(name + '.compile', [rustc, '--edition=2021', src / 'round1_pinned_handles.rs',
                                        '-C', 'opt-level=' + level, '-C', 'panic=abort', '-o', build / name])
            run(name + '.run', build / name, 'pinned')
        command('round1-pinned.ir', [rustc, '--edition=2021', src / 'round1_pinned_handles.rs',
                                    '-C', 'opt-level=3', '-C', 'panic=abort', '--emit=llvm-ir', '-o', ir / 'round1-pinned.O3.ll'])
        status['status'] = 'passed'
        status['phase'] = 'cleanup'
        status['own_build_file_bytes'] = sum(p.stat().st_size for p in build.rglob('*') if p.is_file())
        users = active_users(build)
        status['active_build_users'] = users
        if not args.keep_builds and not users:
            shutil.rmtree(build)
            status['build_cleanup'] = 'completed; receipts and IR retained'
        else:
            status['build_cleanup'] = 'retained for explicit review or active consumer; clean after last consumer'
        status['phase'] = 'complete'
        print('Functional checks passed; assembly/IR require separate interpretation. No timing or size claim.')
        return 0
    except BaseException as error:
        status.update(status='failed', error=repr(error), build_cleanup='isolated outputs retained for failure review; clean after last consumer')
        print(f'FAILED: {error}; evidence retained at {runroot}', file=sys.stderr)
        return 1
    finally:
        (runroot / 'STATUS.json').write_text(json.dumps(status, indent=2) + '\n')


if __name__ == '__main__':
    raise SystemExit(main())
