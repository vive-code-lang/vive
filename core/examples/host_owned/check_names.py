"""Link and run owning methods whose preferred C or file names overlap."""
import ctypes
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
core = here.parents[1]
compiler = Path(sys.argv[1]).resolve() if sys.argv[1:] else core/'.lake/build/bin/nativeOwn'
with tempfile.TemporaryDirectory() as temp:
    out = Path(temp)/'bundle'
    metadata = Path(temp)/'metadata'
    metadata.write_text('')
    source = Path(temp)/'main.vive'
    library = os.path.relpath(here / "names.vive", temp)
    source.write_text(f'pub import "{library}" (owners, same, successor)\n'
                      'method unused<T>(x:T) ok = err =\n')
    subprocess.run([compiler, source, here/'names.api', metadata, out], check=True)
    manifest = json.loads((out/'manifest.json').read_text())
    library = Path(temp)/'methods.so'
    units = sorted(p for p in out.glob('*.c') if p.name != 'geometry.c')
    subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-fPIC', '-shared',
                    '-I', core/'runtime', *units, '-o', library], check=True)
    native = ctypes.CDLL(str(library))
    symbols = [method['symbol'] for method in manifest['methods']]
    if len(set(symbols)) != len(symbols):
        raise ValueError('multiple methods share an exported symbol')
    for owner in manifest['owners']:
        getattr(native, 'vive_host_drop_' + owner['name'])
    expected = {('own', 'x_read'): 9, ('own_x', 'read'): 10,
                ('own', 'drop'): 10, ('drop', 'own'): 9}
    for method in manifest['methods']:
        x, y = ctypes.c_uint64(9), ctypes.c_uint64()
        call = getattr(native, method['symbol'])
        call.argtypes = [ctypes.POINTER(ctypes.c_uint64)] * 2
        call.restype = ctypes.c_uint32
        key = method['owner'], method['name']
        status = call(ctypes.byref(x), ctypes.byref(y))
        if (status, x.value, y.value) != (2, 9, expected.pop(key)):
            raise AssertionError(key)
    if expected:
        raise AssertionError(f'missing methods: {list(expected)}')

    branch, api = Path(temp)/'branch.vive', Path(temp)/'branch.api'
    branch.write_text('pub opaque HostValue\npub proc coin(box:owner, item:HostValue) ok = err =\n'
                      '  branch yes no\nyes:\n  return ok\nno:\n  return err\nend\n')
    api.write_text('type Box coin box\ntype Item coin item\nmethod Box coin coin box\n')
    collisions = [(here/'owners.vive', here/'owners.api', symbol)
                  for symbol in ('vive_host_Queue_new', 'vive_typed_Queue_new', 'vive_host_drop_Queue', 'main')]
    collisions.append((branch, api, 'vv_rt_init_private_at'))
    word = ctypes.c_uint64
    geometry = f'{ctypes.sizeof(word)} {ctypes.alignment(word)}'
    refused = Path(temp)/'refused'
    for source, config, symbol in collisions:
        metadata.write_text(f'HostValue {source} ::std::primitive::u64 {geometry} {symbol}\n')
        run = subprocess.run([compiler, source, config, metadata, refused],
                             capture_output=True, text=True)
        if run.returncode != 1 or symbol not in run.stderr or refused.exists():
            raise AssertionError((symbol, run.returncode, run.stderr))

    # Two names for one worker can request different receivers. Only the
    # shared receiver authorizes queue_front's returned loan.
    source = here/'owners.vive'
    metadata.write_text(f'HostValue {source} ::std::primitive::u64 {geometry} drop_item\n')
    api.write_text((here/'owners.api').read_text() + 'method Queue alias queue_front -\n')
    run = subprocess.run([compiler, source, api, metadata, refused], capture_output=True, text=True)
    assert run.returncode == 1 and 'returned loan requires a shared receiver' in run.stderr, run.stderr
    assert not refused.exists()

    # A generic relay causes specialization to rename its concrete callees.
    source = Path(temp)/'foreign.vive'
    source.write_text('extern c proc provider = foreign_word in n:word ok = err =\n'
                      'proc relay<T>(x:T, n:word) ok = err =\n  call provider n ?\n  return ok\nend\n'
                      'pub proc act(box:owner, n:word) ok = err =\n  call relay<owner> box n ?\n  return ok\nend\n')
    api.write_text('type Box act box\nmethod Box act act box\n')
    metadata.write_text('')
    run = subprocess.run([compiler, source, api, metadata, refused], capture_output=True, text=True)
    assert run.returncode == 1 and "foreign leaf 'provider'" in run.stderr, run.stderr
