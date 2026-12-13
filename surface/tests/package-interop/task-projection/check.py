"""Exercise loaded Source package helpers inside actual task workers."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTATIONS = '4c586d830'
SOURCES = 'ecb446269d'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def identity(path):
    return dict(path=str(path), bytes=path.stat().st_size,
                allocated_bytes=path.stat().st_blocks*512,
                sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def replay(out, *, qualify=True):
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()
    # The original predictions predate the current package syntax.
    revision = git('rev-parse', 'HEAD') if qualify or (ROOT/'.git').exists() else None
    if qualify:
        require(not git('status', '--porcelain', '--untracked-files=no'), 'qualification requires clean tracked sources')
        for name in ('api.vive', 'policy.vive', 'vive.toml', 'CASES.json'):
            pin = EXPECTATIONS if name == 'CASES.json' else SOURCES
            path = HERE/name
            original = subprocess.check_output(['git', 'show', f'{pin}:{path.relative_to(ROOT)}'], cwd=ROOT)
            require(path.read_bytes() == original, f'{name} differs from {pin}')
    out.mkdir(parents=True, exist_ok=False)
    packet = json.loads((HERE/'CASES.json').read_text())
    report = dict(status='running', revision=revision, expectations=EXPECTATIONS if qualify else None,
                  sources=SOURCES if qualify else None, commands=[], observations=[], retired=[],
                  limits='Three manual histories repeated in Reference and pointer-native. No SDK, EAGAIN/event counts, Core purity waiver or native/performance theorem.')
    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')
    tools = [Path(os.environ.get('VIVE_PACKAGE_CORE', ROOT/'core/.lake/build/bin/packageCore')).resolve()]
    before = [identity(p) for p in tools] if qualify else []
    def stamps():
        return [(s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
                for s in (p.stat() for p in tools)]
    initial_stamps = stamps()
    report['tools_before'] = before
    def guard():
        if revision:
            require(git('rev-parse', 'HEAD') == revision, 'HEAD changed')
        require(stamps() == initial_stamps, 'Core executable changed')
        if qualify:
            require(not git('status', '--porcelain', '--untracked-files=no'), 'tracked sources changed')
    def command(label, *args):
        guard()
        argv = [str(ROOT/'vive'), 'package', *map(str, args)]
        result = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=120)
        report['commands'].append(dict(label=label, argv=argv, exit=result.returncode,
                                       stdout=result.stdout, stderr=result.stderr))
        save()
        require(result.returncode == 0, label+': '+result.stderr)
        guard()
        return json.loads(result.stdout)
    code = 1
    try:
        shutil.copytree(HERE, out/'package')
        package, cache, library = out/'package', out/'cache', out/'projection.so'
        command('check', 'check', package, '--cache', cache)
        command('build', 'build', package, '--cache', cache, '-o', library)
        report['library'] = identity(library)
        worker = ctypes.CDLL(str(library)).vive_task_projection_run
        word = ctypes.c_uint64
        worker.argtypes = [word, word, ctypes.POINTER(word), ctypes.POINTER(word)]
        worker.restype = ctypes.c_bool
        for row in packet['cases']:
            expected = row['expected']
            reference = command(row['id'], 'run', package, '--cache', cache,
                                '--entry', 'task_projection.run', '--inputs', *row['inputs'])
            a, b = word(987654321), word(987654322)
            native_ok = worker(*row['inputs'], ctypes.byref(a), ctypes.byref(b))
            observed = dict(id=row['id'], reference=reference,
                            native=dict(ok=native_ok, words=[a.value, b.value]))
            report['observations'].append(observed)
            save()
            tag, payload = expected['words']
            result = dict(tag=('Ok', 'Err')[tag], payload=[payload])
            require(reference == dict(status='ok', result=result) and
                    native_ok == expected['Core_ok'] and [a.value, b.value] == expected['pointer_words'],
                    'manual outcome mismatch: '+row['id'])
        guard()
        after = [identity(p) for p in tools] if qualify else []
        require(after == before, 'Core executable bytes changed')
        report.update(status='passed', counts=dict(manual=3, Reference=3, pointer_native=3), tools_after=after)
        code = 0
    except BaseException as error:
        report.update(status='failed', error=repr(error))
        raise
    finally:
        # Only this run's disposable native outputs, after the last consumer.
        for path in out.rglob('*'):
            if path.is_file():
                with path.open('rb') as stream:
                    elf = stream.read(4) == b'\x7fELF'
                if elf:
                    report['retired'].append(identity(path))
                    path.unlink()
        save()
        (out/'actual.exit').write_text(str(code)+'\n')
    print('Package task projection: 3 Reference / 3 pointer-native manual outcomes passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.output:
        replay(args.output.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix='vive-package-task-projection-') as directory:
            replay(Path(directory)/'run', qualify=False)
