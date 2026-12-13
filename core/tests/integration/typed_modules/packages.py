"""Compare source execution to an independently compiled, instrumented package."""
import ctypes
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def packages(work):
    provider, app = work / 'lib', work / 'app'
    provider.mkdir()
    shutil.copy(HERE / 'store.vive', provider / 'store.vive')
    (provider / 'vive.toml').write_text('''[package]
language="1"
name="store"
version="1"
sources=["store.vive"]
[dependencies]
std={modules=["map","packed_bytes","utf8"]}
''')
    app.mkdir()
    main = app / 'consumer.vive'
    shutil.copy(HERE / main.name, main)
    reader = HERE / 'reader.vive'
    shutil.copy(reader, app / reader.name)
    places = HERE / 'places.vive'
    shutil.copy(places, app / places.name)
    manifest = app / 'vive.toml'
    manifest.write_text('''[package]
language="1"
name="app"
version="1"
[dependencies]
store={path="../lib"}
std={modules=["utf8"]}
[[module]]
name="consumer"
sources=["consumer.vive"]
[[module]]
name="reader"
sources=["reader.vive"]
[[module]]
name="places"
sources=["places.vive"]
[exports]
"places.run"="vive_places"
"reader.read"="vive_read"
"consumer.exercise"="vive_query"
''')

    def command(action, path, *args):
        return [sys.executable, '-S', CORE.parent/'vive', 'package', action, path,
                '--cache', work / 'cache', *args]

    def run(*args):
        return json.loads(subprocess.check_output(command(*args)))

    index = work / 'index'
    index.mkdir()
    shutil.copy(HERE / 'std_map.vive', index / 'index.vive')
    (index / 'vive.toml').write_text('''[package]
language="1"
name="index"
version="1"
[dependencies]
std={modules=["map","packed_bytes","utf8"]}
[[module]]
name="index"
sources=["index.vive"]
''')
    assert run('run', index, '--entry', 'index.run', '--inputs', '83') == {'status':'ok','result':83}

    mixed = work / 'mixed'
    mixed.mkdir()
    source = mixed / 'mixed.vive'
    shutil.copy(HERE / source.name, source)
    (mixed / 'vive.toml').write_text('''[package]
language="1"
name="mixed"
version="1"
[[module]]
name="mixed"
sources=["mixed.vive"]
''')
    for n,expected in [(8,9), (9,None), (10,None)]:
        result = {'status': 'err' if expected is None else 'ok', 'result': expected}
        ref = subprocess.check_output([CORE / '.lake/build/bin/vive', 'run', source, 'test', str(n)])
        assert json.loads(ref) == run('run', mixed, '--entry','mixed.test','--inputs',str(n)) == result
    source.write_text(source.read_text().replace('round(Temp(x))', 'round(x)'))
    error = subprocess.run(command('check', mixed), capture_output=True, text=True)
    assert error.returncode == 1 and 'Temp, found word' in error.stderr, error.stderr

    assert run('run', app, '--entry', 'consumer.exercise', '--inputs', '2') == {'status':'ok','result':84}

    # The same caller can resolve a neighboring source file or a package
    # export. Replay uses the saved lexical graph and the provider's frame.
    cli = CORE / '.lake/build/bin/vive'
    ref = json.loads(subprocess.check_output([cli, 'run', places, 'run', '71']))
    assert ref == run('run', app, '--entry', 'places.run', '--inputs', '71') == {'status':'ok','result':71}
    image = work / 'reader.vir'
    subprocess.run([cli, 'opt', 'repro', reader, 'read', '--out', image], check=True)
    replay = [cli, 'opt', 'replay', image, 'read', '--emit', 'reference', '--']
    invalid = subprocess.run([*replay, '10'], capture_output=True, text=True)
    assert invalid.returncode == 1 and 'outside Digit' in invalid.stderr, invalid.stderr
    for n, expected in [(8,9), (9,None)]:
        ref = json.loads(subprocess.check_output([*replay, str(n)]))
        result = {'status': 'err' if expected is None else 'ok', 'result': expected}
        assert ref == result
    assert run('run', app, '--entry', 'reader.read', '--inputs', '8') == {'status':'ok','result':9}

    # Intercept allocator calls in both separately compiled halves. Compare
    # identical setup/teardown with zero, one and many borrowed lookups.
    hooks = work / 'alloc.c'
    hooks.write_text('''#include <stdlib.h>
#include <stdint.h>
extern _Bool vive_places(uint64_t, uint64_t *);
_Bool nested(uint64_t n, uint64_t *v) { return vive_places(n, v); }
extern _Bool vive_read(uint64_t, uint64_t *);
_Bool read_digit(uint64_t n, uint64_t *v) { return vive_read(n, v); }
extern _Bool vive_query(uint64_t, uint64_t *);
_Bool exercise(uint64_t n, uint64_t *v) { return vive_query(n, v); }
static size_t calls;
void *vmalloc(size_t n) { ++calls; return malloc(n); }
void *vcalloc(size_t n, size_t w) { ++calls; return calloc(n, w); }
void *vrealloc(void *p, size_t n) { ++calls; return realloc(p, n); }
size_t vive_calls(void) { size_t n = calls; calls = 0; return n; }
''')
    flags = [f'--cflag=-D{name}=v{name}' for name in ['malloc','calloc','realloc']]
    obj = work / 'alloc.o'
    subprocess.run([os.getenv('CC','cc'), '-fPIC', '-c', hooks, '-o', obj], check=True)
    run('pack', provider, *flags, '--no-summaries', '-o', work / 'store.vpkg')
    shutil.rmtree(provider)
    payload, = run('signature', work / 'store.vpkg', '--entry', 'payload')['signatures']
    assert payload['type_params'] == ['T']
    assert payload['success'] == [{'name': 'value', 'type': 'ref<T>@map'}]
    manifest.write_text(manifest.read_text().replace('path="../lib"','artifact="../store.vpkg"'))
    dylib = work / 'consumer.so'
    archive = work / 'app.a'
    run('build', app, *flags, '--kind', 'static', '-o', archive)
    subprocess.run([os.getenv('CC','cc'), '-shared', obj, archive, '-o', dylib], check=True)
    lib = ctypes.CDLL(str(dylib))
    word = ctypes.c_uint64
    lib.exercise.argtypes = [word, ctypes.POINTER(word)]
    lib.exercise.restype = ctypes.c_bool
    lib.vive_calls.restype = ctypes.c_size_t
    attempts = []
    for rounds in [0,1,64]:
        value = word()
        assert lib.exercise(rounds, ctypes.byref(value)) and value.value == rounds * 42
        attempts.append(lib.vive_calls())
    assert attempts[0] and len(set(attempts)) == 1, attempts

    lib.nested.argtypes = lib.exercise.argtypes
    lib.nested.restype = ctypes.c_bool
    assert lib.nested(71, ctypes.byref(value)) and value.value == 71
    lib.read_digit.argtypes = lib.exercise.argtypes
    lib.read_digit.restype = ctypes.c_bool
    for n, expected in [(8,9), (9,None), (10,None)]:
        result = word(99)
        accepted = lib.read_digit(n, ctypes.byref(result))
        assert (accepted, result.value) == (expected is not None, 99 if expected is None else expected)

    main.write_text(main.read_text().replace('ref.load(n,field,', 'drop map\n        ref.load(n,field,'))
    error = subprocess.run(command('check', app), capture_output=True, text=True)
    assert error.returncode == 1 and 'live read' in error.stderr, error.stderr
    print('Archived generic lookup passed. Allocation attempts for 0, 1, 64 queries:', attempts)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        packages(Path(tmp).resolve())
