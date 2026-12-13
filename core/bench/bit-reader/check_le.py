"""Check LSB-first fields, unary prefixes and incremental reflected CRC32 on page boundaries."""
import argparse
import ctypes as C
from contextlib import contextmanager
import mmap
import os
from pathlib import Path
import random
import subprocess
import tempfile
import zlib

CORE=Path(__file__).resolve().parents[2]
PROBE='''
import std.bit_reader_le (bits_read_le, bits_ones_le)
import std.crc32 (crc32_ieee_update)
import std.crc32_step (crc32_ieee_step8)

pub proc bit_result in src:bytes pos:word n:word unary:word value?:word next?:word ok = value next err =
  eq unary 0 -> fixed run
fixed:
  call bits_read_le src pos n value ?
  jump done
run:
  call bits_ones_le src pos n value ?
done:
  set next pos
  return ok
end
pub proc crc_result in src:bytes state:word out?:word ok = out err =
  call crc32_ieee_update src state ?
  set out state
  return ok
end
pub proc crc_entry in state:word out?:word ok = out err =
  call crc32_ieee_step8 state ?
  set out state
  return ok
end
'''

@contextmanager
def guarded(data):
    page=mmap.PAGESIZE
    with mmap.mmap(-1,2*page) as mem:
        base=C.addressof(C.c_char.from_buffer(mem))
        protect=C.CDLL(None,use_errno=True).mprotect
        assert protect(C.c_void_p(base+page),C.c_size_t(page),0)==0
        addr=base+page-len(data)
        if data:C.memmove(addr,data,len(data))
        yield addr

def suite(lib):
    word=C.c_uint64;ptr=C.c_void_p;sz=C.c_size_t;out=C.POINTER(word)
    bits=lib.vive_bit_result;bits.argtypes=[ptr,sz,word,word,word,out,out];bits.restype=C.c_bool
    crc=lib.vive_crc_result;crc.argtypes=[ptr,sz,word,out];crc.restype=C.c_bool
    entry=lib.vive_crc_entry;entry.argtypes=[word,out];entry.restype=C.c_bool
    for state in [*range(256),256,511,1<<32,(1<<64)-1]:
        expected=state
        for _ in range(8):
            expected=(expected>>1)^(0xedb88320 if expected&1 else 0)
        result=word()
        assert entry(state,C.byref(result)) and result.value==expected
    rng=random.Random(701);counts=[0,0,0,0]
    for n in [0,1,2,7,8,9,16,24]:
        for data in [bytes(n),b"\xff"*n,bytes(rng.randrange(256) for _ in range(n)),b"\xff"*(n//2)+bytes(range(n-n//2))]:
            val=int.from_bytes(data,"little")
            with guarded(data) as addr:
                for pos in range(8*n+3):
                    for unary,widths in ((0,(0,1,2,3,7,8,9,15,24,31,32,57,63,64,65)),(1,(0,1,7,16,63,64,105,255,2**64-1))):
                        for width in widths:
                            left=max(0,8*n-pos);shifted=val>>pos
                            if unary:
                                run=(shifted^(shifted+1)).bit_length()-1
                                ok=pos<=8*n and run<left and run<=width;want=run;end=pos+run+1
                            else:
                                ok=pos<=8*n and width<=min(64,left);want=shifted&((1<<width)-1);end=pos+width
                            result=word(991);cursor=word(992)
                            assert bits(addr,n,pos,width,unary,C.byref(result),C.byref(cursor))==ok
                            assert (result.value,cursor.value)==((want,end) if ok else (991,992))
                            counts[unary if ok else 2]+=1
                for split in range(n+1):
                    state=0xffffffff
                    for offset,length in ((0,split),(split,n-split)):
                        new=word();assert crc(addr+offset,length,state,C.byref(new));state=new.value
                    assert state^0xffffffff==zlib.crc32(data)
                    counts[3]+=1
    return counts

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native-c",type=Path,default=CORE/".lake/build/bin/nativeC")
    ap.add_argument("--cc",default=os.environ.get("CC","cc"))
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-le-reader-") as name:
        tmp=Path(name).resolve();probe=tmp/"probe.vive"
        probe.write_text(PROBE)
        files=[]
        for func in ("bit_result","crc_result","crc_entry"):
            path=tmp/(func+".c")
            with path.open("w") as out:subprocess.run([a.native_c.resolve(),"export",probe,func,"vive_"+func],stdout=out,check=True)
            files.append(path)
        so=tmp/"bits.so"
        subprocess.run([a.cc,"-O3","-std=c11","-shared","-fPIC","-I",CORE/"runtime",*files,"-o",so],check=True)
        print(*suite(C.CDLL(str(so))))

if __name__=="__main__":main()
