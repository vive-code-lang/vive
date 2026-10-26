"""Verify physical incompleteness can be distinguished from a rejected MP3 Huffman call."""
import argparse
import ctypes as C
import json
from pathlib import Path
import subprocess as sp
import sys

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];sys.path.insert(0,str(HERE))
from huffman_check import corpus
U=C.c_uint64; W=C.POINTER(U); SENT=0x6dadc781


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--native',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--ffmpeg-source',type=Path,required=True);p.add_argument('--cc',default='cc');a=p.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    cs=[]
    for mod,proc in [('huffman_try','mp3_huff_try'),('huffman','mp3_huff_pair'),('huffman','mp3_huff_quad')]:
        c=out/(proc+'.c');cs.append(c)
        with c.open('wb') as f:sp.run([a.native.resolve(),'export',HERE/(mod+'.vive'),proc,'vive_'+proc],stdout=f,check=True)
    path=out/'try.so';sp.run([a.cc,'-O2','-I',ROOT/'core/runtime','-fPIC','-shared',*cs,'-o',path],check=True);lib=C.CDLL(str(path))
    for fn,n in [(lib.vive_mp3_huff_try,3),(lib.vive_mp3_huff_pair,3),(lib.vive_mp3_huff_quad,2)]:
        fn.argtypes=[C.c_void_p,C.c_size_t,U,U,U]+[W]*n;fn.restype=C.c_bool
    cases=out/'cases.bin';corpus(a.ffmpeg_source,cases);raw=cases.read_bytes();counts=[0,0,0]
    for i in range(0,len(raw),12):
        book,start,limit,n=raw[i:i+4];data=raw[i+4:i+12];complete=U(SENT);pos=U(SENT);val=U(SENT)
        ok=lib.vive_mp3_huff_try(data,n,start,limit,book,C.byref(complete),C.byref(pos),C.byref(val))
        if start>limit:
            assert not ok and (complete.value,pos.value,val.value)==(SENT,SENT,SENT);counts[2]+=1;continue
        assert ok
        end=U();x=U();y=U()
        if book<32:
            strict=lib.vive_mp3_huff_pair(data,n,start,limit,book,C.byref(end),C.byref(x),C.byref(y));v=(x.value&65535)|((y.value&65535)<<16)
        else:
            strict=lib.vive_mp3_huff_quad(data,n,start,limit,book-32,C.byref(end),C.byref(x));v=x.value
        counts[int(strict)]+=1
        assert (complete.value,pos.value,val.value)==((1,end.value,v) if strict else (0,start,0))
    # A logical limit may exceed storage. Present bits can finish a symbol;
    # an absent next fragment reports incomplete. Aliased outputs are invalid.
    for start,limit,book,expect in [(0,9,1,(1,1,0)),(9,9,1,(0,9,0)),(0,0,34,None)]:
        outs=[U(SENT) for _ in range(3)];got=lib.vive_mp3_huff_try(b'\x80',1,start,limit,book,*(C.byref(x) for x in outs))
        assert got==(expect is not None) and tuple(x.value for x in outs)==(expect or (SENT,)*3)
    outword=U(SENT)
    assert not lib.vive_mp3_huff_try(b'x',1,0,8,0,*([C.byref(outword)]*3)) and outword.value==SENT
    receipt={'complete':counts[1],'incomplete':counts[0],'bad_cursor':counts[2],'explicit_fragment_and_alias_cases':4}
    (out/'try-results.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))

if __name__=='__main__':main()
