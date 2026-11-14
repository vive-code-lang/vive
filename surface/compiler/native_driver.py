"""Build or execute emitted Core through its public toolchain."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from .model import PROFILE
from .json_wire import encode

CORE = Path(__file__).resolve().parents[2] / 'core'


def tool(name):
    path = CORE / '.lake/build/bin' / name
    if not path.is_file():
        raise RuntimeError(f'Core tool {name} is unavailable; build the pinned core toolchain first')
    return str(path)


def command(args, *, timeout=60):
    result = subprocess.run([str(x) for x in args], cwd=CORE, capture_output=True,
                            text=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError(f'tool failed ({result.returncode}): {args[0]}\n{result.stderr[-3000:]}')
    return result.stdout


def observe(text, result_type, result_bounds=None):
    data = json.loads(text)
    if data.get('status') == 'err':
        return {'status': 'trap'}
    if data.get('status') != 'ok':
        raise RuntimeError('unexpected Core result status')
    values = [r['word'] for r in data['rows'] if r.get('word') is not None]
    if len(values) != 1:
        raise RuntimeError('unexpected Core result shape')
    if result_type == 'Bool' and values[0] not in (0, 1):
        raise RuntimeError('invalid Bool result from Core')
    value = values[0]
    if result_bounds is not None and result_bounds[0] < 0 and value >= 1 << 63:
        value -= 1 << 64
    return encode({'status': 'ok', 'value': bool(value) if result_type == 'Bool' else value})


def execute(args, generated, result_type, result_bounds=None):
    if args.command == 'build' and not args.output:
        raise ValueError('build requires --output')
    size_flags = []
    if args.command == 'build' and args.opt == 's':
        if sys.platform.startswith('linux'):
            size_flags = ['-ffunction-sections', '-fdata-sections', '-Wl,--gc-sections']
        elif sys.platform == 'darwin':
            size_flags = ['-Wl,-dead_strip']
        else:
            raise RuntimeError(f'size builds are unsupported on platform {sys.platform}')
    with tempfile.TemporaryDirectory(prefix='vive-surface-') as directory:
        directory = Path(directory)
        core = directory / 'program.vive'; core.write_text(generated)
        command([tool('vive'), 'check-exe', core])
        if args.command == 'run':
            result = observe(command([tool('vive'), 'run', core, '--observe']), result_type, result_bounds)
            print(json.dumps(result)); return 0 if result['status'] == 'ok' else 1
        c = directory / 'program.c'; c.write_text(command([tool('nativeC'), '--observe', core]))
        cc = os.environ.get('CC') or shutil.which('cc') or shutil.which('clang')
        if not cc:
            raise RuntimeError('C compiler unavailable; native stage cannot be skipped')
        # Fresh temporary binary: a failed build never publishes partial output.
        binary = directory / 'program'
        command([cc, '-std=c11', '-O'+args.opt, *size_flags, '-DVIVE_OBSERVE=1', '-pthread',
                 '-I', CORE / 'runtime', c, CORE / 'runtime/runtime.c', '-o', binary])
        output = args.output.resolve()
        with tempfile.NamedTemporaryFile(dir=output.parent, delete=False) as temp:
            temporary = Path(temp.name)
        try:
            shutil.copyfile(binary, temporary); temporary.chmod(0o755)
            os.replace(temporary, output)
        finally:
            temporary.unlink(missing_ok=True)
        print(json.dumps({'status': 'built', 'profile': PROFILE,
                          'format': 'Core observation JSON executable',
                          'bytes': output.stat().st_size}))
        return 0
