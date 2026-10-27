"""Compare automatic copy-loop lowering with the Core machine and a byte oracle."""
import argparse
import ctypes as ct
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
LAYOUTS = [('u8', 1), ('u16le', 2), ('u16be', 2), ('u24le', 3), ('u24be', 3),
           ('u32le', 4), ('u32be', 4), ('u64le', 8), ('u64be', 8)]
SENTINEL = 0xc001cafe


def program():
    pieces = ['import storage']
    profiles = [(layout, width, layout, 'copy_' + layout, 'ordinary') for layout, width in LAYOUTS]
    profiles += [('u32le', 4, 'u32be', 'reverse_fields', 'ordinary'),
                 ('u64le', 8, 'u64le', 'accept_short', 'accept'),
                 ('u16le', 2, 'u16le', 'add_marker', 'mark'),
                 ('u32le', 4, 'u32le', 'start_one', 'offset')]
    for read, width, write, name, kind in profiles:
        views = 'dst:mutbytes src:bytes' if read.endswith('be') else 'src:bytes dst:mutbytes'
        args = 'dst src' if read.endswith('be') else 'src dst'
        stop = 'done' if kind == 'accept' else 'bad'
        tail = ('lt i size -> byte done' if width % 2 == 0 else 'eq i size -> done byte')
        group = '' if width == 1 else f"""group:
  sub left size i
  {f'lt left {width} -> tail wide' if width in (3, 4) else f'le {width} left -> wide tail'}
wide:
  bytes.read v src i {read} ?
  bytes.write dst i {write} v else {stop}
  add i i {width}
  jump group
"""
        marker = '  bytes.store dst 0 0x9d ?\n' if kind == 'mark' else ''
        offset = 1 if kind == 'offset' else 0
        pieces.append(f"""private proc impl_{name} in {views} ok = err =
  locals size:word i:word left:word v:word
  bytes.len size src
  set i {offset}
{group}tail:
  {tail}
byte:
  bytes.load v src i ?
  bytes.store dst i v else {stop}
{marker}  add i i 1
  jump tail
done:
  return ok
bad:
  return err
end

proc {name} in src:bytes dst:mutbytes out?:word ok = out err =
  call impl_{name} {args} ?
  bytes.len out src
  return ok
end""")
    return '\n\n'.join(pieces) + '\n', profiles


def expected(profile, source, before):
    read, width, write, name, kind = profile
    n, m = len(source), len(before)
    i = 1 if kind == 'offset' else 0
    result = bytearray(before)
    if i > n:
        return False, bytes(result)
    while i + width <= n:
        if i + width > m:
            return kind == 'accept', bytes(result)
        raw = source[i:i+width]
        result[i:i+width] = raw if read == write else raw[::-1]
        i += width
    while i < n:
        if i >= m:
            return kind == 'accept', bytes(result)
        result[i] = source[i]
        if kind == 'mark': result[0] = 0x9d
        i += 1
    return True, bytes(result)


def cases(profiles):
    for p in profiles:
        width = p[1]
        for n in (*range(20), 23, 24, 25, 31, 32, 33, 63, 64, 65, 97):
            src = bytes((37 * i + 11) % 256 for i in range(n))
            for m in sorted({0, 1, width - 1, width, width + 1, n//2, max(0,n-1), n, n+1, n+8}):
                dst = bytes((17 * i + 0xa5) % 256 for i in range(m))
                ok, after = expected(p, src, dst)
                yield p[3], src, dst, ok, after


def ref(core, source, fixtures, work):
    def nums(b): return ','.join(map(str,b)) or '-'
    path = work/'cases.txt'
    with path.open('w') as f:
        for name,src,dst,ok,after in fixtures:
            print(name, nums(src), nums(dst), len(src) if ok else '-', nums(after), file=f)
    subprocess.run(['lake','env','lean','--run',HERE/'Reference.lean',source,path],cwd=core,check=True)


def native(core, source, profiles, fixtures, cc, work):
    units=[]
    for p in profiles:
        name=p[3]
        file=work/(name+'.c')
        with file.open('w') as out:
            subprocess.run([core/'.lake/build/bin/nativeC','export',source,name,'vive_'+name],stdout=out,check=True)
        admitted = 'vv_copy_disjoint(' in file.read_text()
        assert admitted == (name.startswith('copy_')), (name,admitted)
        units.append(file)
    lib=work/'copies.so'
    subprocess.run([cc,'-std=c11','-O3','-fPIC','-shared','-I',core/'runtime',*units,'-o',lib],check=True)
    module=ct.CDLL(str(lib))
    for name,src,dst,ok,after in fixtures:
        f=getattr(module,'vive_'+name)
        f.argtypes=[ct.c_void_p,ct.c_size_t,ct.c_void_p,ct.c_size_t,ct.POINTER(ct.c_uint64)]
        f.restype=ct.c_bool
        for base in (1,4,7):
            def blob(data): return bytes([0xa9])*base+data+bytes([0xfa])*8
            a=ct.create_string_buffer(blob(src));b=ct.create_string_buffer(blob(dst))
            out=ct.c_uint64(SENTINEL)
            actual=f(ct.byref(a,base),len(src),ct.byref(b,base),len(dst),ct.byref(out))
            assert (actual,out.value,a.raw[:-1],b.raw[:-1])==(ok,len(src) if ok else SENTINEL,blob(src),blob(after)),(name,len(src),len(dst),base)
    print(f'{len(profiles)} procedures, {3 * len(fixtures)} return, result, source, destination and canary checks')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--core',type=Path,default=HERE.parents[2])
    ap.add_argument('--work',type=Path,required=True)
    ap.add_argument('--cc')
    args=ap.parse_args()
    core=args.core.resolve();work=args.work.resolve();work.mkdir(exist_ok=True,parents=True)
    text,profiles=program()
    source=work/'work.vive';source.write_text(text)
    fixtures=list(cases(profiles))
    if args.cc:native(core,source,profiles,fixtures,args.cc,work)
    else:ref(core,source,fixtures,work)
