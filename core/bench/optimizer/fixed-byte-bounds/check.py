"""Exercise fixed extents on joined branches, changed witnesses and mutating refusals."""
import argparse
import ctypes as C
import itertools
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MAX = 2**64 - 1
SENTINEL = 0xface879abc218567

def cases():
    rng = random.Random(581)
    for name,n,mode,value in itertools.product(("fields","joined","clobbered","threshold","projected"),
                                               (0,1,2,5,7,8,9,10,16,32),(0,1,7,MAX),(0,255,65535,65536,MAX)):
        original = rng.randbytes(n)
        after = bytearray(original)
        out = None
        if name == "fields":
            if n:
                after[0] = 93
                if n < 9:
                    out = n
                elif value < 65536:
                    out = int.from_bytes(after[1:9],"little")
                    after[2:4] = value.to_bytes(2,"big")
        elif name == "threshold":
            out = int.from_bytes(after[5:8],"big") if n >= 8 else value
        elif name == "projected":
            if n == 8:
                out = after[7]
                if mode < n:
                    after[mode] = value if value <= 255 else 121
                    if value <= 255:
                        out = after[7]
        elif n >= 8:
            out = int.from_bytes(after[:8],"big" if name == "joined" else "little")
        yield name,original,mode,value,out,bytes(after)

def check(core,cc,work):
    rows = list(cases())
    encode = lambda data: ",".join(map(str,data)) or "-"
    record = work/"cases"
    record.write_text("".join(f"{name} {encode(data)} {mode} {v} {out if out is not None else '-'} {encode(after)}\n"
                              for name,data,mode,v,out,after in rows))
    subprocess.run(["lake","env","lean","--run",HERE/"Reference.lean",HERE/"fields.vive",record],cwd=core,check=True)
    calls = 0
    for name, group in itertools.groupby(rows,lambda row:row[0]):
        source = work/(name+".c")
        with source.open("w") as f:
            subprocess.run([core/".lake/build/bin/nativeC","export",HERE/"fields.vive",name,"vive_probe"],
                           check=True,stdout=f)
        lib = work/(name+".so")
        subprocess.run([cc,"-std=c11","-O2","-shared","-fPIC","-I",core/"runtime",source,"-o",lib],check=True)
        fn = C.CDLL(str(lib)).vive_probe
        fn.argtypes = [C.c_void_p,C.c_size_t,C.c_uint64,C.c_uint64,C.POINTER(C.c_uint64)]
        fn.restype = C.c_bool
        for _,data,mode,v,out,after in group:
            for pad in (0,1,7):
                initial = b"\xA5"*pad + data + b"\xB7"*11
                storage = C.create_string_buffer(initial)
                result = C.c_uint64(SENTINEL)
                ok = fn(C.byref(storage,pad),len(data),mode,v,C.byref(result))
                assert (ok,result.value,storage.raw) == (out is not None,out if out is not None else SENTINEL,
                                                         initial[:pad]+after+initial[pad+len(data):]+b"\0")
                calls += 1
    print(f"{calls} native return, region and canary frames matched")

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--core",type=Path,default=HERE.parents[2])
    ap.add_argument("--cc",default="cc")
    args=ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.core.resolve(),args.cc,Path(tmp))
