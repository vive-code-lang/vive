"""Check exact slice bounds and the checked scalar path for overlapping ranges."""
import argparse
import ctypes as ct
import mmap
from pathlib import Path
import subprocess
from check import HERE, LAYOUTS, SENTINEL, program


def entry(module, name):
    func=getattr(module,name)
    func.argtypes=[ct.c_void_p,ct.c_size_t,ct.c_void_p,ct.c_size_t,ct.POINTER(ct.c_uint64)]
    func.restype=ct.c_bool
    return func


def model(data,src,dst,n,m,w):
    result=bytearray(data)
    at=0
    while at<n:
        count=w if n-at>=w else 1
        if at+count>m:return False,bytes(result)
        result[dst+at:dst+at+count]=result[src+at:src+at+count]
        at+=count
    return True,bytes(result)


def check(core, work, cc):
    source=work/'loops.vive';source.write_text(program()[0])
    exports=[]
    for layout,w in LAYOUTS:
        name='copy_'+layout
        c=work/(name+'.c')
        text=subprocess.check_output([core/'.lake/build/bin/nativeC','export',source,name,'vive_public_'+name],text=True)
        # Probe the same internal worker without the public ABI's required alias rejection.
        text+=f'''
bool shared_{name}(const uint8_t *s, size_t n, uint8_t *d, size_t m, uint64_t *out) {{
    vv_bytes x = {{s,n}};
    vv_mutbytes y = {{d,m}};
    return vv_rt_p_0(x,y,out);
}}
'''
        c.write_text(text);exports.append(c)
    lib=work/'edges.so'
    subprocess.run([cc,'-std=c11','-O3','-march=x86-64-v3','-fPIC','-shared','-I',core/'runtime',*exports,'-o',lib],check=True)
    mod=ct.CDLL(str(lib))
    count=0
    data=bytes((37*i+11)%256 for i in range(128))
    for layout,w in LAYOUTS:
        fn=entry(mod,'shared_copy_'+layout);public=entry(mod,'vive_public_copy_'+layout)
        for src,dst in ((0,0),(1,2),(2,1),(0,7),(7,0),(8,8),(3,40),(40,3)):
            for n in (0,1,w,2*w+1,15,16,17,32,33):
                for m in sorted({0,max(0,n-1),n,n+1}):
                    backing=ct.create_string_buffer(data);p=ct.addressof(backing);out=ct.c_uint64(SENTINEL)
                    ok,after=model(data,src,dst,n,m,w)
                    assert fn(p+src,n,p+dst,m,ct.byref(out))==ok
                    assert out.value==(n if ok else SENTINEL) and backing.raw[:-1]==after
                    backing=ct.create_string_buffer(data);p=ct.addressof(backing);out.value=SENTINEL
                    overlap=n and m and src<dst+m and dst<src+n
                    passed=public(p+src,n,p+dst,m,ct.byref(out))
                    assert passed==(ok and not overlap) and out.value==(n if passed else SENTINEL)
                    assert backing.raw[:-1]==(data if overlap else after)
                    count+=2
    print(f'{count} internal and public normal/refusal/alias frames matched')
    page=mmap.PAGESIZE
    protect=ct.CDLL(None,use_errno=True).mprotect;protect.argtypes=[ct.c_void_p,ct.c_size_t,ct.c_int]
    guards=0
    with mmap.mmap(-1,6*page) as mem:
        base=ct.addressof(ct.c_char.from_buffer(mem))
        for j in (0,2,3,5):
            if protect(base+j*page,page,0):raise OSError(ct.get_errno(),'mprotect')
        for layout,w in LAYOUTS:
            fn=entry(mod,'vive_public_copy_'+layout)
            for n in (*range(34),63,64,65):
                for m in sorted({0,max(0,n-1),n,n+1}):
                    for source in (base+page,base+2*page-n):
                        for target in (base+4*page,base+5*page-m):
                            before=bytes([0x65])*m;ct.memmove(source,data,n);ct.memmove(target,before,m)
                            ok,after=model(data[:n]+before,0,n,n,m,w)
                            out=ct.c_uint64(SENTINEL)
                            assert fn(source,n,target,m,ct.byref(out))==ok and out.value==(n if ok else SENTINEL)
                            assert ct.string_at(source,n)==data[:n] and ct.string_at(target,m)==after[n:]
                            guards+=1
    print(f'{guards} calls at protected page boundaries matched')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--core',type=Path,default=HERE.parents[2])
    p.add_argument('--cc',required=True);p.add_argument('--work',type=Path,required=True)
    a=p.parse_args();d=a.work.resolve();d.mkdir(exist_ok=True,parents=True);check(a.core.resolve(),d,a.cc)
