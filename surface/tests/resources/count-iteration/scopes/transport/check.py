"""Qualify typed Result transport using deliberately correct and wrong callees."""
import argparse
from importlib import import_module
import json
import os
from pathlib import Path
import signal
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[6]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
run_process = import_module('surface.tests.cross_layer.processes').run_process
INPUTS = {1: [11, 0, 0], 2: [11, 22, 0], 3: [11, 22, 33]}
OUTPUTS = {0: [7, 9, 0], 1: [91, 92, 93], 2: [77, 92, 93], 3: [7, 92, 0]}
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def require(value, message):
    if not value:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--cc', default='/usr/sbin/clang')
    args = parser.parse_args()
    out = args.artifacts.absolute()
    require(out == out.resolve() and out.is_relative_to(ROOT / '.local'), 'use a canonical ignored task directory')
    out.mkdir(mode=0o700, exist_ok=False)
    report = dict(status='running', source_revision=args.source_revision, commands=[], observations=[],
                  refused_padding=[], cleanup=[], failures=[], Core_executed=False, Source_executed=False)
    binaries = []

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(report, indent=2) + '\n')
        temporary.replace(out / 'report.json')

    def unchanged():
        require(subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip() == args.source_revision,
                'HEAD changed during transport qualification')
        for name in ('result.c', 'driver.c', 'check.py'):
            path = HERE / name
            require(path.read_bytes() == subprocess.check_output(
                ['git', 'show', args.source_revision + ':' + path.relative_to(ROOT).as_posix()], cwd=ROOT),
                'transport source differs from committed revision')

    def run(label, argv):
        unchanged()
        row = dict(label=label, argv=list(map(str, argv)), outcome='attempted')
        report['commands'].append(row); save()
        result = run_process(row['argv'], cwd=ROOT, timeout=120, env={**os.environ,
            'ASAN_OPTIONS': 'detect_leaks=1:halt_on_error=1:abort_on_error=1',
            'UBSAN_OPTIONS': 'halt_on_error=1:print_stacktrace=1'})
        row.update(outcome='completed', returncode=result.returncode, stdout=result.stdout, stderr=result.stderr)
        save(); unchanged()
        return result

    save()
    try:
        version = run('cc-version', [args.cc, '--version'])
        require(version.returncode == 0, 'C compiler unavailable')
        for width in (1, 2, 3):
            for profile, flags in MODES.items():
                label = str(width) + '-' + profile
                binary = out / label; binaries.append(binary)
                built = run(label + '-build', [args.cc, '-std=c11', *flags,
                    '-Werror=implicit-function-declaration', '-Werror=incompatible-pointer-types',
                    '-DVIVE_R2_INPUT_WORDS=' + str(width), HERE / 'result.c', HERE / 'driver.c', '-o', binary])
                require(built.returncode == 0, 'transport build failed')
                for mode in (0, 1, 2, 3):
                    actual = run(label + '-mode-' + str(mode), [binary, mode])
                    require(actual.returncode == 0 and not actual.stderr, 'transport observation failed')
                    value = json.loads(actual.stdout)
                    expected = dict(ok=mode in (0, 3), calls=1, inputs=INPUTS[width], outputs=OUTPUTS[mode])
                    require(value == expected, 'transport hid or changed a callee observation')
                    report['observations'].append(dict(width=width, profile=profile, mode=mode, actual=value)); save()
                for mode in ({1: (4, 5), 2: (5,), 3: ()}[width]):
                    refused = run(label + '-padding-' + str(mode), [binary, mode])
                    require(refused.returncode == -signal.SIGABRT and not refused.stdout and
                            'invalid-padding-entered-callee' not in refused.stderr,
                            'invalid driver padding reached the callee')
                    report['refused_padding'].append(dict(width=width, profile=profile, mode=mode)); save()
        require(len(report['observations']) == 36 and len(report['refused_padding']) == 9, 'incomplete transport cohort')
        report['status'] = 'passed-typed-Result-observer-transport'
    except BaseException as error:
        report['status'] = 'failed-typed-Result-observer-transport'
        report['failures'].append(dict(type=type(error).__name__, message=str(error)))
        save(); raise
    finally:
        for path in binaries:
            if not path.exists():
                continue
            require(path.is_file() and not path.is_symlink() and path.parent == out, 'unowned transport output')
            active = []
            for proc in Path('/proc').iterdir():
                if proc.name.isdigit():
                    try:
                        if (proc / 'exe').resolve() == path:
                            active.append(int(proc.name))
                    except (OSError, RuntimeError):
                        pass
            require(not active, 'active transport output; retain it')
            size = path.stat().st_blocks * 512; path.unlink()
            report['cleanup'].append(dict(path=path.name, allocated_bytes=size, removed=True))
        save()
    print('Passed36 typed transport observations/9 setup refusals; retired9 builds.')


if __name__ == '__main__':
    main()
