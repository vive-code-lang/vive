"""Exercise post-map effects, result words, owner release, overlap and refusal."""

import argparse
import ctypes as ct
import itertools
import mmap
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
WORD = ct.c_uint64
SENTINEL = 0xdeadbeefedcab001
ENTRIES = ('marked', 'refused', 'fallible_pair')


def build(core, work, cc):
    subprocess.run(['lake', 'env', 'lean', '--run', HERE / 'Continuation.lean',
                    HERE / 'continuation.vive', work], cwd=core, check=True)
    header = work / 'counts.h'
    header.write_text('#include <stddef.h>\nvoid *test_calloc(size_t,size_t);\nvoid test_free(void *);\n'
                      '#define VV_CALLOC test_calloc\n#define VV_FREE test_free\n')
    counts = work / 'counts.c'
    counts.write_text('#include <stdlib.h>\nint attempts, released, deny;\n'
                      'void *test_calloc(size_t n,size_t w){++attempts;return deny?NULL:calloc(n,w);}\n'
                      'void test_free(void *p){if(p)++released;free(p);}\n')
    units = []
    for name in ENTRIES:
        path = work / (name + '.c')
        with path.open('a') as f:
            f.write(f'\nbool inner_{name}(const uint8_t *s,size_t n,uint8_t *d,size_t m,uint64_t *out) {{\n'
                    '    vv_bytes src = {s,n}; vv_mutbytes dst = {d,m};\n'
                    '    return vv_p_0(&src, &dst, out);\n}\n')
        units.append(path)
    out = work / 'continuations.so'
    subprocess.run([cc, '-std=c11', '-O3', '-shared', '-fPIC', '-include', header,
                    '-I', core / 'runtime', *units, counts, '-o', out], check=True)
    return ct.CDLL(str(out))


def wanted(name, initial, start, target, n, cap, enter, deny):
    data = bytearray(initial)
    owns = name != 'fallible_pair'
    allocated = int(owns and enter)
    released = int(allocated and not deny)
    if not enter or owns and deny or n % 2 or cap < n:
        return False, SENTINEL, data, allocated, released
    for i in range(0, n, 2):
        pair = data[start+i:start+i+2]
        if not owns and pair == b'\x34\x12':
            return False, SENTINEL, data, allocated, released
        data[target+i:target+i+2] = pair[::-1]
    if owns and n:
        data[target] = 173
    if name == 'refused':
        return False, SENTINEL, data, allocated, released
    return True, n + (17 if owns else 0), data, allocated, released


def exercise(lib):
    attempts, released, deny = (ct.c_int.in_dll(lib, n) for n in ('attempts','released','deny'))
    calls = 0
    for name, internal in itertools.product(ENTRIES, (False, True)):
        f = getattr(lib, ('inner_' if internal else 'vive_') + name)
        f.argtypes = [ct.c_void_p,ct.c_size_t,ct.c_void_p,ct.c_size_t,ct.POINTER(WORD)]
        f.restype = ct.c_bool
        for n in (0,1,2,3,4,6,7,16,32,62,64):
            start = 80
            for target, cap, refuse in itertools.product((48,79,80,81,83,160), sorted({0,max(n-1,0),n,n+1}), (0,1)):
                initial = bytearray((i*43+11)%256 for i in range(242))
                initial[start+2:start+4] = b'\x34\x12'
                shared = n and cap and start < target+cap and target < start+n
                want = wanted(name, initial, start, target, n, cap, internal or not shared, refuse)
                buf = ct.create_string_buffer(bytes(initial)); addr = ct.addressof(buf); out = WORD(SENTINEL)
                attempts.value = released.value = 0; deny.value = refuse
                ok = f(addr+start,n,addr+target,cap,ct.byref(out))
                assert (ok,out.value,buf.raw[:-1],attempts.value,released.value) == want, (name,internal,n,target,cap,refuse)
                calls += 1
    return calls


def boundaries(lib):
    # The first and last bytes outside each accessible page are inaccessible.
    page = mmap.PAGESIZE
    f = lib.vive_marked
    ct.c_int.in_dll(lib, 'deny').value = 0
    protect = ct.CDLL(None).mprotect
    protect.argtypes = [ct.c_void_p,ct.c_size_t,ct.c_int]
    count = 0
    with mmap.mmap(-1, 6*page) as mem:
        base = ct.addressof(ct.c_char.from_buffer(mem))
        for k in (0,2,3,5):
            assert protect(base+k*page,page,0) == 0
        for n in (0,1,2,3,4,6,16,32,62,64,126,128,254,256,1024):
            for cap in sorted({0,max(n-1,0),n,n+1}):
                for src, dst in itertools.product((base+page,base+2*page-n), (base+4*page,base+5*page-cap)):
                    data = bytes((i*37+7)%256 for i in range(n))
                    ct.memmove(src,data,n); ct.memset(dst,89,cap)
                    ok, result, memory, _, _ = wanted('marked', data+bytes([89])*cap, 0,n,n,cap,True,False)
                    out = WORD(SENTINEL)
                    assert f(src,n,dst,cap,ct.byref(out)) == ok
                    assert (out.value,ct.string_at(src,n),ct.string_at(dst,cap)) == (result,data,memory[n:])
                    count += 1
    return count


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--core', type=Path, required=True)
    cli.add_argument('--out', type=Path, required=True)
    cli.add_argument('--cc', required=True)
    args = cli.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    lib = build(args.core.resolve(), out, args.cc)
    print(f'{exercise(lib)} continuation/alias/ownership calls and {boundaries(lib)} protected calls')


if __name__ == '__main__':
    main()
