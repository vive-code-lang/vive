"""Check H.264 entropy exports against hand-written bit strings and authored coefficient blocks."""
import argparse
import ctypes as C
import json
import random
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from generate_tables import array
from source_tree import checked_sources

CORE = HERE.parents[2] / "core"
U8, U64, SIZE = C.c_uint8, C.c_uint64, C.c_size_t
MASK = (1 << 64) - 1
SENTINEL = 0xDEADCAFE

def build(native, runtime, out, cc):
    paths = []
    with checked_sources(runtime,out) as port:
        for name in ("h264_ue", "h264_se", "h264_cavlc"):
            unit = out / (name+".c")
            with unit.open("w") as f:
                subprocess.run([native,"export",port/("cavlc.vive" if name=="h264_cavlc" else "bits.vive"),
                                name,"vive_"+name],stdout=f,check=True)
            paths.append(unit)
    so = out/"entropy.so"
    subprocess.run([cc,"-std=c11","-O2","-fPIC","-shared","-I",runtime,*paths,"-o",so],check=True)
    lib = C.CDLL(str(so))
    for name in ("h264_ue","h264_se","h264_cavlc"):
        fn=getattr(lib,"vive_"+name); fn.restype=C.c_bool
        fn.argtypes=[C.POINTER(U8),SIZE,U64,U64]+([U64,U64] if name=="h264_cavlc" else [])+[C.POINTER(U8),SIZE,C.POINTER(U64)]
    return lib

def window(bits, start=0):
    # Nonzero padding is present physically; the logical limit excludes it.
    s=("1011010"[:start]+bits+"10101010"); s+="0"*(-len(s)%8)
    return int(s,2).to_bytes(len(s)//8,"big")

def invoke(fn, data, start, stop, cfg=(), capacity=68):
    out=(U8*72)(*([0xa5]*72)); end=U64(SENTINEL)
    ptr=(U8*len(data)).from_buffer_copy(data)
    ok=fn(ptr,len(data),start,stop,*cfg,out,capacity,C.byref(end))
    if not ok:
        assert bytes(out)==b"\xa5"*72 and end.value==SENTINEL, "refusal did not preserve output"
        return None
    assert bytes(out)[capacity:]==b"\xa5"*(72-capacity)
    return end.value,bytes(out[:capacity])

def field(value, width):
    return format(value,f"0{width}b") if width else ""

def codebook(src, name):
    return [[field(code,w) if w else None for (w,code) in zip(l,b,strict=True)]
            for l,b in zip(array(src,name+"_len"),array(src,name+"_bits"),strict=True)]

class Writer:
    def __init__(self, source):
        self.tokens = (codebook(source,"coeff_token") + codebook(source,"chroma_dc_coeff_token")
                       + codebook(source,"chroma422_dc_coeff_token"))
        self.zeros = {4:codebook(source,"chroma_dc_total_zeros"),8:codebook(source,"chroma422_dc_total_zeros"),
                      16:codebook(source,"total_zeros")}
        self.runs = codebook(source,"run")

    def code(self, coeff, nc):
        active=[(i,v) for i,v in enumerate(coeff) if v][::-1]
        total=len(active); maxcoef=len(coeff); ones=0
        for _,v in active[:3]:
            if abs(v)!=1: break
            ones+=1
        group = {-1:4,-2:5}.get(nc,0 if nc<2 else 1 if nc<4 else 2 if nc<8 else 3)
        bits=self.tokens[group][total*4+ones]
        if not total: return bits
        for _,v in active[:ones]: bits+=str(int(v<0))
        suffix=int(total>10 and ones<3)
        for k,(_,v) in enumerate(active[ones:]):
            code=2*abs(v)-2+int(v<0) - (2 if k==0 and ones<3 else 0)
            for prefix in range(29):
                width=4 if prefix==14 and suffix==0 else prefix-3 if prefix>=15 else suffix
                lo=(min(prefix,15)<<suffix)+(15 if prefix>=15 and not suffix else 0)
                if prefix>=16: lo+=(1<<(prefix-3))-4096
                if 0<=code-lo<(1<<width):
                    bits+="0"*prefix+"1"+field(code-lo,width)
                    break
            else: raise ValueError("level not representable by pinned FFmpeg")
            suffix=max(suffix,1)
            if abs(v)>3<<(suffix-1) and suffix<6: suffix+=1
        zeros=active[0][0]+1-total
        if total<maxcoef: bits+=self.zeros[maxcoef if maxcoef in (4,8) else 16][total-1][zeros]
        for (prev,_),(cur,_) in zip(active,active[1:]):
            if not zeros: break
            run=prev-cur-1
            bits+=self.runs[min(7,zeros)-1][run]
            zeros-=run
        return bits

def residual(lib,nc,coeff,bits,start,truncate):
    data=window(bits,start); fn=lib.vive_h264_cavlc; end=start+len(bits)
    val=invoke(fn,data,start,end,(nc,len(coeff)))
    assert val and val[0]==end,(nc,coeff,bits,start,val)
    words=[int.from_bytes(val[1][i:i+4],"little",signed=True) for i in range(0,68,4)]
    assert words==[sum(x!=0 for x in coeff),*coeff,*([0]*(16-len(coeff)))],(nc,bits,coeff,words)
    count=0
    if truncate:
        for cut in range(start,end):
            assert invoke(fn,data,start,cut,(nc,len(coeff))) is None,(nc,bits,start,cut)
            count+=1
    return count

def cases(writer):
    rng=random.Random(264)
    # All six tables; every legal (TotalCoeff,TrailingOnes) combination.
    for maximum,nc in [(4,-1),(8,-2),(15,0),(15,3),(16,4),(16,8),(16,16),(16,1)]:
        for total in range(maximum+1):
            for ones in range(min(3,total)+1):
                sites=sorted(rng.sample(range(maximum),total),reverse=True)
                coeff=[0]*maximum
                for i,at in enumerate(sites):
                    mag=1 if i<ones else rng.choice([2,3,4,7,9,14,18,33,65,1024,8193,16399])
                    coeff[at]=rng.choice([-mag,mag])
                yield nc,coeff,writer.code(coeff,nc),rng.randrange(8), (total in (1,4,maximum) and ones<=1)
    # A high run forces the final run_before table; escape values cross level-prefix 14, 15 and 16.
    for val in [8,-9,15,-16,17,-18,2050,-2064,4100,-8209,16777400]:
        coeff=[0]*16; coeff[0]=val; coeff[15]=-1
        yield 2,coeff,writer.code(coeff,2),3,True

def fixture_lines(vectors):
    lines=[]
    for nc,coeff,bits,start,_ in vectors:
        data=window(bits,start)
        lines.append(f"{nc} {len(coeff)} {start} {start+len(bits)} {data.hex()} "+" ".join(map(str,coeff)))
    return "\n".join(lines)+"\n"

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native",type=Path,default=CORE/".lake/build/bin/nativeC")
    p.add_argument("--runtime",type=Path,default=CORE/"runtime")
    p.add_argument("--ffmpeg-source",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True); p.add_argument("--cc",default="cc")
    p.add_argument("--sanitize",action="store_true",help="also run ASan/UBSan on byte-exact allocations")
    a=p.parse_args(); a.out=a.out.resolve(); a.out.mkdir(parents=True,exist_ok=True)
    lib=build(a.native.resolve(),a.runtime.resolve(),a.out,a.cc)
    writer=Writer((a.ffmpeg_source/"libavcodec/h264_cavlc.c").read_text())
    words=refusals=0
    for value in [0,1,2,3,4,19,255,256,65535,2**32-1,2**63,2**64-2]:
        s=bin(value+1)[2:]; bits="0"*(len(s)-1)+s
        for start in (0,1,7):
            data=window(bits,start); end=start+len(bits)
            for name,expected in [("ue",value),("se",(value+1)//2 if value&1 else -(value//2))]:
                fn=getattr(lib,"vive_h264_"+name)
                nextbit,out=invoke(fn,data,start,end,capacity=8)
                assert nextbit==end and int.from_bytes(out,"little")==expected&MASK
                words+=1
                for cut in [start,end-1]:
                    assert invoke(fn,data,start,cut,capacity=8) is None
                    refusals+=1
    # Hand-authored six-bit example from H.264 Table 9-5 and 9-7. One -1 at scan index 2.
    coeff=[0]*16; coeff[2]=-1
    trunc=residual(lib,0,coeff,"011010",0,True)
    vectors=1
    for nc,coeff,bits,start,truncate in cases(writer):
        trunc+=residual(lib,nc,coeff,bits,start,truncate); vectors+=1
    for nc,maxcoef,start,stop,cap in [(0,16,2,1,68),(0,16,0,25,68),(0,16,0,6,67),(-2,4,0,6,68),(17,16,0,6,68),(0,12,0,6,68)]:
        assert invoke(lib.vive_h264_cavlc,window("011010"),start,stop,(nc,maxcoef),cap) is None
    invalid=[
        (0,16,"0"*16),  # An unassigned coeff_token prefix.
        (8,15,writer.tokens[3][4*16+3]),  # TotalCoeff exceeds the AC block.
        (8,16,writer.tokens[3][4]+"0"*29+"1"+"0"*26),  # Unrepresentable level escape.
        (8,15,writer.tokens[3][5]+"0"+writer.zeros[16][0][15]),  # Fifteen zeros and a level won't fit.
        (8,16,writer.tokens[3][10]+"00"+writer.zeros[16][1][7]+writer.runs[6][14]),  # run exceeds zeros_left.
    ]
    for nc,maxcoef,bits in invalid:
        assert invoke(lib.vive_h264_cavlc,window(bits),0,len(bits),(nc,maxcoef)) is None
    bits="0"*64+"1"+"0"*64
    for fn in (lib.vive_h264_ue,lib.vive_h264_se):
        assert invoke(fn,window(bits),0,len(bits),capacity=8) is None
        assert invoke(fn,window("1"),0,1,capacity=7) is None
    report={"exp_golomb_cases":words,"exp_golomb_truncated":refusals,"authored_coefficient_blocks":vectors,
                      "truncated_residual_views":trunc,"invalid_extent_context_or_capacity":6,
                      "invalid_cavlc_code_or_run":len(invalid),"invalid_exp_golomb_or_output":4}
    if a.sanitize:
        exe=a.out/"entropy-sanitized"
        subprocess.run([a.cc,"-std=c11","-O1","-g","-fsanitize=address,undefined","-fno-omit-frame-pointer",
                        "-I",a.runtime.resolve(),a.out/"h264_cavlc.c",HERE/"sanitized.c","-o",exe],check=True)
        checked=subprocess.run([exe],input=fixture_lines(cases(writer)),text=True,capture_output=True,check=True)
        report["asan_ubsan_exact_spans"]=json.loads(checked.stdout)
    print(json.dumps(report,indent=2))

if __name__=="__main__": main()
