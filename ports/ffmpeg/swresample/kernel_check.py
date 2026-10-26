"""Compare the checked FIR to a scalar model with a closed-form rational clock."""
import argparse
import ctypes as C
from pathlib import Path
from random import Random
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def signed(x, bits):
    return ((x + (1 << (bits - 1))) % (1 << bits)) - (1 << (bits - 1))


def model(src, bank, taps, stride, phases, phase, frac, den, step, rem, linear, count, bits=16):
    origin, advance = phase * den + frac, step * den + rem
    dest = []
    for t in range(count):
        absolute, f = divmod(origin + advance * t, den)
        s, p = divmod(absolute, phases)
        shift = 15 if bits == 16 else 30
        def sums(row):
            products = [src[s+i] * bank[row*stride+i] for i in range(taps)]
            rounding = 1 << (shift-1)
            if bits == 16:
                return signed(rounding + sum(products[::2]), 32) + signed(sum(products[1::2]), 32)
            return signed(rounding + sum(products), 64)
        value = sums(p)
        if linear:
            delta = signed(sums(p + 1) - value, 2*bits)
            if bits == 16:
                weighted = (abs(delta) * f) // den
            else:
                weighted = (abs(delta) // den) * f
            value = signed(value + weighted * (1 if delta >= 0 else -1), 2*bits)
        dest.append(max(-(1 << (bits-1)), min((1 << (bits-1)) - 1, value >> shift)))
    absolute, f = divmod(origin + count * advance, den)
    used, next_phase = divmod(absolute, phases)
    return dest, (used, next_phase, f)


def kernel(build, runtime, native, cc):
    build.mkdir(parents=True, exist_ok=True)
    sources=[]
    for module, entry in [('fir','swr_fir_s16'),('integer','swr_fir_integer'),('point','swr_point')]:
        source=build/(module+'.c')
        with source.open('w') as stream:
            subprocess.run([native,'export',HERE/(module+'.vive'),entry,'vive_'+entry], stdout=stream,check=True)
        sources.append(source)
    library = build/'kernels-test.so'
    subprocess.run([cc, '-shared', '-fPIC', '-O2', '-I', runtime, *sources, '-o', library], check=True)
    dll = C.CDLL(str(library))
    rng = Random(189621)
    direct={}
    for bits in (16,32):
        samples=0
        unit=bits//8
        func=dll.vive_swr_fir_s16 if bits==16 else dll.vive_swr_fir_integer
        func.restype=C.c_bool
        func.argtypes = [C.c_void_p,C.c_size_t] * 3 + [C.c_uint64] * (11 if bits==16 else 13) + [C.POINTER(C.c_uint64)] * 3
        for case in range(512):
            count, taps, phases, den = rng.randint(1, 24), rng.randint(1, 18), rng.choice([1,2,3,7,19]), rng.randint(1,100000)
            stride=(taps+7)&-8
            phase,frac,step,rem=rng.randrange(phases*3),rng.randrange(den),rng.randrange(3*phases+1),rng.randrange(den)
            linear,big=(case>>1)&1,case&1
            end=(phase*den+frac+count*(step*den+rem))//(den*phases)
            limit=1<<(bits-1)
            def cells(n):
                return [rng.choice([-limit,limit-1,rng.randrange(-limit,limit)]) for _ in range(n)]
            data,weights=cells(end+taps+1),cells((phases+1)*stride)
            expected,state=model(data,weights,taps,stride,phases,phase,frac,den,step,rem,linear,count,bits)
            fmt=('>' if big else '<'); code='h' if bits==16 else 'i'
            src=struct.pack(fmt+str(len(data))+code,*data);bank=struct.pack(fmt+str(len(weights))+code,*weights)
            dst=C.create_string_buffer(unit*count); outputs=[C.c_uint64() for _ in range(3)]
            extra=[] if bits==16 else [unit,0]
            ok=func(src,len(src),bank,len(bank),dst,len(dst),count,taps,stride,phases,phase,frac,den,step,rem,
                    linear,big,*extra,*(C.byref(v) for v in outputs))
            assert ok and tuple(v.value for v in outputs)==state, (bits,case,state)
            assert struct.unpack(fmt+str(count)+code,dst.raw)==tuple(expected), (bits,case)
            samples+=count
        direct['s'+str(bits)]={'banks':512,'samples':samples}
    point=dll.vive_swr_point;point.restype=C.c_bool
    point.argtypes=[C.c_void_p,C.c_size_t]*2+[C.c_uint64]*7+[C.POINTER(C.c_uint64)]*4
    decisions=0
    for i in range(384):
        unit=(2,4,8)[i%3]; den=rng.randint(1,65536);inc=rng.randint(1,5*den)
        frames=rng.randint(1,1024);limit=rng.randint(0,800);frac=rng.randrange(den)
        src=rng.randbytes(unit*frames); n=min(limit,(frames*den-frac+inc-1)//inc)
        start=(frac<<32)//den+1;step=(inc<<32)//den+1
        offsets=[((start+t*step)>>32)*unit for t in range(n)]
        expected=b''.join(src[o:o+unit] for o in offsets)
        dst=C.create_string_buffer(limit*unit);outs=[C.c_uint64() for _ in range(4)]
        assert point(src,len(src),dst,len(dst),frames,limit,unit,0,frac,den,inc,*(C.byref(v) for v in outs))
        used,tail=divmod(frac+n*inc,den)
        assert tuple(v.value for v in outs)==(n,used,0,tail) and dst.raw[:len(expected)]==expected
        decisions+=n
    direct['point']={'windows':384,'samples':decisions}
    binary=build/'safety'
    subprocess.run([cc,'-std=c11','-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all',
                    '-include',HERE/'no_alloc.h','-I',HERE,'-I',runtime,HERE/'safety.c',*sources,'-o',binary],check=True)
    subprocess.run([binary],check=True)
    return {'seed':189621,'direct':direct,'byte_orders':['little','big']}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--out', type=Path, required=True); cli.add_argument('--runtime', type=Path, required=True)
    cli.add_argument('--native', type=Path, required=True); cli.add_argument('--cc', default='cc')
    a = cli.parse_args()
    print(kernel(a.out.resolve(), a.runtime.resolve(), a.native.resolve(), a.cc))
