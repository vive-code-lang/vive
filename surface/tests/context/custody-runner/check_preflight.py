# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent pure runner preflight; no bootstrap, worker or query execution.

Root selects the reviewed runner buffer before running this checker. The five
installation images are expected input data only. Synthetic requests/outputs and
a fake transport grant no runtime, provider, language or execution authority.
"""
import argparse
import base64
import builtins
from copy import deepcopy
from dataclasses import FrozenInstanceError, replace
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import types
from unittest.mock import patch

IMAGES = (
    ('approval.json', 15882, 'b986224d996956bfdb54d78f4b0e4f695f54675c'),
    ('bundle.json', 662030, 'bb2a74514c0b8589287c3e671d4d4ad08ca659c5'),
    ('captured_loader.py', 9766, 'ba1ca5fe1d561ee85f720184e3cc8fb20169b805'),
    ('manifest.json', 14826, 'cfcb75876d0026b5a587f295f8b86e7cc2dae528'),
    ('profile.json', 8520, 'ea8967282c7550c9d400e1fa45568f83eb5c71a5'))
PURE = (
    ('surface.tools.source_file', 'surface/tools/source_file.py', 777, '543ee5a35ea05935debfaf9112b50777dd97b509'),
    ('surface.tools.custody_selection', 'surface/tools/custody_selection.py', 4362, '83c77d837ce54b9f2357e13fb560ad864b6975d3'),
    ('surface.tools.linux_processes', 'surface/tools/linux_processes.py', 4686, 'ac4b2db41d7bb290bc9c78144357560458f64e59'))
ENV = dict(PATH='/usr/sbin:/usr/bin:/bin', LC_ALL='C.UTF-8', TZ='UTC')
REQUEST = dict(schema='internal-captured-bridge-request/1', source='/component/source.vive',
    provider='/component/provider.vive', artifact='/component/query.elf', build_record='/component/owner.json',
    selection=dict(function=3, function_span=[11, 1, 11, 7], statement=2, head_span=[14, 3, 14, 5]))


def need(condition, message):
    if not condition:
        raise AssertionError(message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8')


def identity(info):
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns, info.st_mode)


def known_file(path, size, digest):
    need(not path.is_symlink() and path.resolve(strict=True) == path, 'expected regular canonical input')
    before = path.stat(); need(stat.S_ISREG(before.st_mode), 'expected regular input')
    with path.open('rb') as stream:
        raw = stream.read(size+1)
    need(identity(before) == identity(path.stat()), 'expected input changed')
    need(len(raw) == size and blob(raw) == digest, 'expected input bytes differ: '+str(path))
    return raw, identity(before)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path.cwd())
    parser.add_argument('--installation', type=Path, required=True)
    parser.add_argument('--runner', type=Path, required=True)
    parser.add_argument('--runner-bytes', type=int, required=True)
    parser.add_argument('--runner-blob', required=True)
    args = parser.parse_args()
    root = args.root.resolve(strict=True); installation = args.installation.resolve(strict=True)
    runner_path = args.runner.resolve(strict=True)
    runner_raw, _ = known_file(runner_path, args.runner_bytes, args.runner_blob)
    sources = [(name, root/path, *known_file(root/path, size, digest)[:1])
               for name, path, size, digest in PURE]
    originals = {name:known_file(installation/name, size, digest) for name, size, digest in IMAGES}
    guards = dict(process=0, language_or_encoder_import=0, network=0, unexpected_write=0)
    state = dict(forbid_input_io=False)
    calls = []; controls = []; positives = 0
    namespaces = ('surface', 'surface.tools', 'surface.tests', 'surface.tests.cross_layer')
    permitted = set(namespaces) | {row[0] for row in PURE} | {'surface.tools.custody_runner'}
    original_import = builtins.__import__

    def refuse(kind):
        guards[kind] += 1
        raise AssertionError('preflight forbids '+kind)

    def guarded_import(name, globals=None, locals=None, fromlist=(), level=0):
        absolute = importlib.util.resolve_name('.'*level+name, globals['__package__']) if level else name
        if (absolute == 'surface' or absolute.startswith('surface.') or
                absolute == 'compiler' or absolute.startswith('compiler.')) and absolute not in permitted:
            refuse('language_or_encoder_import')
        return original_import(name, globals, locals, fromlist, level)

    with tempfile.TemporaryDirectory(prefix='vive-custody-runner-preflight-') as temporary:
        scratch = Path(temporary).resolve()

        def audit(event, values):
            if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn', 'os.kill', 'os.killpg') or event.startswith('os.exec'):
                refuse('process')
            if event.startswith('socket.'):
                refuse('network')
            if event == 'open':
                path, mode, flags = values
                writing = (type(mode) is str and any(c in mode for c in 'wax+')) or (
                    type(flags) is int and flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND))
                if writing and not (isinstance(path, (str, bytes, os.PathLike)) and Path(os.fsdecode(path)).is_relative_to(scratch)):
                    refuse('unexpected_write')
                if state['forbid_input_io'] and isinstance(path, (str, bytes, os.PathLike)):
                    need(Path(os.fsdecode(path)) != installation and installation not in Path(os.fsdecode(path)).parents,
                         'malformed request reached installation IO')

        sys.dont_write_bytecode = True
        builtins.__import__ = guarded_import
        sys.addaudithook(audit)
        for name in namespaces:
            need(name not in sys.modules, 'unexpected Surface import before setup')
            module = types.ModuleType(name); module.__path__ = []
            sys.modules[name] = module
            if '.' in name:
                parent, _, child = name.rpartition('.'); setattr(sys.modules[parent], child, module)

        def load(name, path, raw):
            module = types.ModuleType(name); module.__file__ = str(path); module.__package__ = name.rpartition('.')[0]
            sys.modules[name] = module
            parent, _, child = name.rpartition('.'); setattr(sys.modules[parent], child, module)
            exec(compile(raw, str(path), 'exec', dont_inherit=True), module.__dict__)
            return module

        for name, path, raw in sources:
            load(name, path, raw)
        runner = load('surface.tools.custody_runner', runner_path, runner_raw)
        launcher = runner.FIXED_LAUNCHER
        need(type(launcher) is str and len(launcher.encode('utf-8')) == 2832 and
             blob(launcher.encode('utf-8')) == '66bd5828055acbf9fdb9284098aacdc366db9a76', 'independently selected launcher differs')
        transport = sys.modules['surface.tools.linux_processes']
        next_result = [subprocess.CompletedProcess(['synthetic'], 0, b'raw\x00\xff', b'')]

        def fake_process(argv, **kwargs):
            calls.append((deepcopy(argv), deepcopy(kwargs)))
            if isinstance(next_result[0], Exception):
                raise next_result[0]
            return next_result[0]

        def denied(label, function, *, request_io=False):
            count = len(calls); state['forbid_input_io'] = request_io
            try:
                try:
                    function()
                except (ValueError, OSError) as error:
                    controls.append(dict(case=label, error=type(error).__name__))
                else:
                    raise AssertionError('accepted '+label)
            finally:
                state['forbid_input_io'] = False
            need(len(calls) == count, 'invalid input called transport')

        def prepared(directory=installation):
            nonlocal positives
            request = deepcopy(REQUEST); answer = runner.prepare_request(directory, request)
            need(type(answer) is runner.PreparedWorker, 'PreparedWorker type')
            need(answer.request_bytes == canonical(REQUEST), 'canonical owned request without LF')
            envelope = dict(bootstrap_b64=base64.b64encode(originals['captured_loader.py'][0]).decode('ascii'),
                profile_b64=base64.b64encode(originals['profile.json'][0]).decode('ascii'),
                bundle_b64=base64.b64encode(originals['bundle.json'][0]).decode('ascii'), request=deepcopy(REQUEST))
            need(type(answer.stdin) is bytes and answer.stdin == canonical(envelope)+b'\n'
                 and len(answer.stdin) <= 2*1024*1024, 'complete owned four-key stdin envelope')
            request['selection']['function'] = 99
            need(answer.request_bytes == canonical(REQUEST), 'caller mutation reached prepared request')
            need(type(answer.inputs) is tuple and len(answer.inputs) == 5, 'five immutable input rows')
            for row, (name, size, digest) in zip(answer.inputs, IMAGES):
                need(type(row) is runner.InputObject and isinstance(row.path, (str, Path))
                     and str(row.path) == str(directory/name) and type(row.bytes) is int
                     and row.bytes == size and row.blob == digest and type(row.identity) is tuple
                     and row.identity == identity((directory/name).stat()), 'complete ordered input row')
            try:
                answer.stdin = b'changed'
            except (FrozenInstanceError, AttributeError):
                pass
            else:
                raise AssertionError('PreparedWorker is mutable')
            try:
                answer.inputs[0].blob = 'changed'
            except (FrozenInstanceError, AttributeError):
                pass
            else:
                raise AssertionError('InputObject is mutable')
            positives += 1
            return answer

        real_open = os.open
        def checked_open(path, flags, *extra, **kwargs):
            # An erroneous blocking FIFO open must fail the checker, not hang it.
            if isinstance(path, (str, bytes, os.PathLike)):
                candidate = Path(os.fsdecode(path))
                if candidate.is_relative_to(scratch) and candidate.exists() and stat.S_ISFIFO(candidate.lstat().st_mode):
                    need(flags & os.O_NONBLOCK, 'candidate attempted blocking FIFO open')
            return real_open(path, flags, *extra, **kwargs)

        with patch.object(transport, 'run_process', side_effect=fake_process), \
             patch('os.open', side_effect=checked_open), \
             patch('subprocess.Popen', side_effect=lambda *a, **k: refuse('process')):
            owned = prepared()
            bad_requests = [[], {**REQUEST, 'extra':True}, {k:v for k,v in REQUEST.items() if k != 'source'}]
            for key in ('source', 'provider', 'artifact', 'build_record'):
                bad_requests.extend({**deepcopy(REQUEST), key:value} for value in ('relative.vive', '', '/bad\0name', True))
            for key, value in (('function', True), ('function', -1), ('statement', 1.0),
                    ('function_span', [1, 1, 2, 3]), ('head_span', [1, 3, 1, 3]),
                    ('head_span', [1, True, 1, 3]), ('head_span', [1, 1, 1]), ('extra', 0)):
                request = deepcopy(REQUEST); request['selection'][key] = value; bad_requests.append(request)
            bad_requests.extend([{**REQUEST, 'selection':None}, {**REQUEST, 'source':'/'+('x'*(256*1024))}])
            for index, request in enumerate(bad_requests):
                denied('malformed-request-'+str(index), lambda r=request:runner.prepare_request(installation, r), request_io=True)

            copy = scratch/'installation'; copy.mkdir()
            for name, _, _ in IMAGES:
                shutil.copyfile(installation/name, copy/name)
            for name, _, _ in IMAGES:
                for kind in ('missing', 'same-length', 'wrong-size', 'symlink', 'fifo'):
                    prepared(copy); target = copy/name; raw = originals[name][0]; target.unlink()
                    if kind == 'same-length':target.write_bytes(bytes([raw[0]^1])+raw[1:])
                    elif kind == 'wrong-size':target.write_bytes(raw+b' ')
                    elif kind == 'symlink':target.symlink_to(installation/name)
                    elif kind == 'fifo':os.mkfifo(target, 0o600)
                    denied(name+'/'+kind, lambda:runner.prepare_request(copy, deepcopy(REQUEST)))
                    if target.exists() or target.is_symlink():target.unlink()
                    target.write_bytes(raw); prepared(copy)

            for mode in (0, 1):
                expected_argv = [sys.executable, '-I', '-S', '-B', *(['-O'] if mode else []), '-c', launcher]
                result = runner.run_worker(owned, interpreter=sys.executable, cwd=str(root), optimize=mode)
                need(result is next_result[0], 'raw CompletedProcess identity')
                need(calls[-1] == (expected_argv, dict(cwd=str(root), stdin=owned.stdin,
                    timeout=600, env=ENV, binary=True)), 'exact argv/environment/stdin transport')
                positives += 1
            options = dict(interpreter=sys.executable, cwd=str(root))
            for key, value in (('interpreter', 'python3'), ('cwd', '.'), ('optimize', True),
                    ('optimize', False), ('optimize', -1), ('optimize', 2), ('optimize', 0.0)):
                denied('invalid-option-'+key+repr(value), lambda k=key,v=value:runner.run_worker(owned, **{**options,k:v}))
            for bad in (None, {}, b'not-prepared'):
                denied('wrong-prepared-type', lambda b=bad:runner.run_worker(b, **options))
            for key, value in (('stdin', ''), ('stdin', b'{}\n'), ('request_bytes', b'{}'),
                    ('inputs', list(owned.inputs)), ('inputs', ()), ('stdin', b'x'*(2*1024*1024+1))):
                denied('malformed-prepared-'+key, lambda k=key,v=value:runner.run_worker(replace(owned, **{k:v}), **options))

            timeout = subprocess.TimeoutExpired(['synthetic'], 600, output=b'partial\x00\xff', stderr=b'err\x00')
            next_result[0] = timeout
            try:runner.run_worker(owned, **options)
            except subprocess.TimeoutExpired as error:need(error is timeout and error.output == b'partial\x00\xff' and error.stderr == b'err\x00', 'timeout was rewritten')
            else:raise AssertionError('timeout swallowed')
            for size in (16384, 16385):
                result = subprocess.CompletedProcess(['synthetic'], 65, b'\x00\xff'*(size//2)+b'x'*(size%2), b'whole\x00stderr\xff')
                next_result[0] = result
                if size == 16384:
                    need(runner.run_worker(owned, **options) is result, 'exact cap raw output changed')
                else:
                    try:runner.run_worker(owned, **options)
                    except runner.OutputBudgetExceeded as error:
                        need(error.result is result and error.stdout is result.stdout and error.stderr is result.stderr
                             and error.returncode == result.returncode, 'overflow result/bytes were lost')
                    else:raise AssertionError('oversize stdout accepted')
                positives += 1
            for name, size, digest in IMAGES:
                need(known_file(installation/name, size, digest) == originals[name], 'original input changed')
            need(not any(guards.values()), 'forbidden operation attempted')
            print(json.dumps(dict(status='passed-pure-runner-preflight', runner=dict(bytes=len(runner_raw), blob=blob(runner_raw)),
                positive_checks=positives, refusal_checks=len(controls), fake_transport_calls=len(calls),
                controls=controls, guards=guards, actual_workers_queries=0, actual_bootstrap_execution=0,
                scope='Pure preparation with selected input bytes and synthetic transport; runtime/launch approval separate.'), indent=2))


if __name__ == '__main__':
    main()
