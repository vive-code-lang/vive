"""Check map capacity preflight, mapper refusal and byte results against Core."""
import argparse
import ctypes as ct
from pathlib import Path
import subprocess
from check import HERE, SENTINEL


def cases():
    for n in (*range(20), 31, 32, 33, 63, 64, 65, 97):
        src = bytes((37 * i + 23) % 256 for i in range(n))
        if n > 4: src = src[:n // 2] + bytes([11, 255]) + src[n // 2+2:]
        for m in sorted({0, 1, max(0,n-1), n, n+1, n+5}):
            dest = bytes((17 * i + 0xa5) % 256 for i in range(m))
            for name in ('simple','captured','inplace','reversed','changing','stopping','swap'):
                if name == 'inplace':
                    yield name,src,dest,m,dest
                    continue
                if n > m or (name == 'swap' and n % 2):
                    yield name,src,dest,None,dest
                    continue
                out = bytearray(dest)
                if name == 'swap': out[:n] = b''.join(src[i:i+2][::-1] for i in range(0,n,2))
                elif name == 'reversed': out[:n] = src[::-1]
                elif name in ('changing','stopping'):
                    for i,v in enumerate(src):
                        if (name=='changing' and v==255) or (name=='stopping' and v==11):
                            yield name,src,dest,None,bytes(out)
                            break
                        out[i] = v + (name=='changing')
                    else: yield name,src,dest,n,bytes(out)
                    continue
                else: out[:n] = src
                yield name,src,dest,n,bytes(out)


def native(core,work,rows,cc):
    units=[]
    for name in sorted({r[0] for r in rows}):
        c=work/(name+'.c')
        with c.open('w') as f:
            subprocess.run([core/'.lake/build/bin/nativeC','export',HERE/'maps.vive',name,'vive_'+name],stdout=f,check=True)
        units.append(c)
    lib=work/'maps.so'
    subprocess.run([cc,'-std=c11','-O3','-fPIC','-shared','-I',core/'runtime',*units,'-o',lib],check=True)
    image=ct.CDLL(str(lib))
    for name,src,dst,result,after in rows:
        f=getattr(image,'vive_'+name)
        f.argtypes=[ct.c_void_p,ct.c_size_t,ct.c_void_p,ct.c_size_t,ct.POINTER(ct.c_uint64)];f.restype=ct.c_bool
        for offset in (1,4,7):
            def frame(b):return bytes([0x5c])*offset+b+bytes([0xa8])*8
            a=ct.create_string_buffer(frame(src));b=ct.create_string_buffer(frame(dst));out=ct.c_uint64(SENTINEL)
            ok=f(ct.byref(a,offset),len(src),ct.byref(b,offset),len(dst),ct.byref(out))
            assert (ok,out.value,a.raw[:-1],b.raw[:-1])==(result is not None,result if result is not None else SENTINEL,frame(src),frame(after)),(name,len(src),len(dst))
    print(f'{3*len(rows)} full native map frames matched')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--core',type=Path,default=HERE.parents[2]);p.add_argument('--work',type=Path,required=True);p.add_argument('--cc')
    args=p.parse_args();core=args.core.resolve();work=args.work.resolve();work.mkdir(parents=True,exist_ok=True)
    rows=list(cases())
    if args.cc:native(core,work,rows,args.cc)
    else:
        path=work/'cases.txt'
        def nums(b):return ','.join(map(str,b)) or '-'
        with path.open('w') as f:
            for name,src,dst,result,after in rows:
                print(name,nums(src),nums(dst),'-' if result is None else result,nums(after),file=f)
        subprocess.run(['lake','env','lean','--run',HERE/'Reference.lean',HERE/'maps.vive',path],cwd=core,check=True)
