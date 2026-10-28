"""Exercise the Rust-host layout and the checked buffer's allocation outcomes."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]


def host(core, out):
    cc = os.environ.get('CC', 'clang-18')
    rust = os.environ.get('RUSTC', 'rustc')
    provider = out / 'provider'
    native = out / 'native'
    provider.mkdir()
    obj = provider / 'provider.o'
    rlib = provider / 'libshrink_provider.rlib'
    sp.run([rust, '--edition=2024', '--crate-name=shrink_provider', '--crate-type=rlib', '-O', '-Cpanic=abort',
            f'--emit=obj={obj},link={rlib}', HERE / 'provider.rs'], check=True)
    geometry = provider / 'geometry.bin'
    sp.run(['objcopy', '--dump-section', f'.vive_host_geometry={geometry}', obj], check=True)
    size, align = struct.unpack('<QQ', geometry.read_bytes())
    assert (size, align) == (64, 64)
    metadata = out / 'metadata'
    source = HERE / 'host.vive'
    metadata.write_text(f'HostValue {source} shrink_provider::Value {size} {align} vive_drop_shrink_value\n')
    sp.run([core / '.lake/build/bin/nativeOwn', source, HERE / 'host.api', metadata, native], check=True)
    manifest = json.loads((native / 'manifest.json').read_text())
    trim, = (m for m in manifest['methods'] if m['name'] == 'trim')
    assert not trim['allocation_free']
    cflags = ['-O2', '-std=c11', '-I', core / 'runtime']
    geom_exe = out / 'geometry'
    sp.run([cc, *cflags, native / 'geometry.c', '-o', geom_exe], check=True)
    values = out / 'geometry.txt'
    values.write_bytes(sp.check_output([geom_exe]))
    api = out / 'api.rs'
    sp.run([sys.executable, CORE / 'tools/host_owned/render_rust.py', '--thread-neutral-provider',
            native / 'manifest.json', values, api], check=True)
    objects = []
    for unit in sorted(p for p in native.glob('*.c') if p.name != 'geometry.c'):
        product = unit.with_suffix('.o')
        sp.run([cc, *cflags, '-fsanitize=address,undefined', '-fno-sanitize-recover=all',
                '-c', unit, '-o', product], check=True)
        objects.append(product)
    sp.run(['ar', 'rcs', out / 'libvive_shrink.a', *objects], check=True)
    exe = out / 'host'
    sp.run([rust, '--edition=2024', '-O', '-Cpanic=abort', '-Clinker=' + cc,
            '-Clink-arg=-fsanitize=address,undefined', '-L', str(out), '-l', 'static=vive_shrink',
            '--extern', f'shrink_provider={rlib}', HERE / 'host.rs', '-o', exe],
           env=os.environ | {'VIVE_HOST_OWNED_API': str(api)}, check=True)
    sp.run([exe], check=True)


def reference(core):
    bins = core / '.lake/build/bin'
    source = HERE / 'budget.vive'
    refused = sp.run([bins / 'vive', 'check', HERE / 'held.vive'], capture_output=True, text=True)
    assert refused.returncode == 1 and "'vec' has a live read span or reference" in refused.stderr, refused.stderr
    cases = [(0, 0, 0), (7, 0, 0), (7, 0, 3), (7, 2, 0), (7, 2, 4),
             (7, 2, 7), (7, 2, 2**64 - 1), (7, 7, 1), (32, 17, 8), (32, 17, 23)]
    histories = 0
    for cap, length, floor in cases:
        target = min(cap, max(length, floor))
        for limit in sorted({max(0, cap-1), cap, cap+target-1 if target else cap, cap+target, cap+target+1}):
            for deny in (-1, 0, 1, 2):
                options = ['--max-elements', str(limit)]
                if deny >= 0:
                    options += ['--deny-allocation', str(deny)]
                if cap and (cap > limit or deny == 0):
                    want = dict(status='err', result=None)
                elif 0 < target < cap and (cap + target > limit or deny == 1):
                    want = dict(status='ok', result=65536 + cap)
                else:
                    want = dict(status='ok', result=target)
                args = [bins / 'nativeC', 'reference', source, 'budget', *map(str, (cap, length, floor)), *options]
                got = json.loads(sp.check_output(args))
                assert got == want, (cap, length, floor, limit, deny, got, want)
                histories += 1
    print(f'{histories} allocation budget outcomes and one rejected resident loan')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--compiler-core', type=Path, default=CORE)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir()
    host(args.compiler_core.resolve(), out)
    reference(args.compiler_core.resolve())
