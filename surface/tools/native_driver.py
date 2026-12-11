"""Build or execute emitted Core through its public toolchain."""
import json
from pathlib import Path
import subprocess

PROFILE = 'scalar-0'
from .json_wire import encode

CORE = Path(__file__).resolve().parents[2] / 'core'


def tool(name):
    path = CORE / '.lake/build/bin' / name
    if not path.is_file():
        raise RuntimeError(f'Core tool {name} is unavailable; build the pinned core toolchain first')
    return str(path)


def command(args, *, timeout=60, env=None):
    result = subprocess.run([str(x) for x in args], cwd=CORE, capture_output=True,
                            text=True, timeout=timeout, env=env)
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
