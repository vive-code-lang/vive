import ctypes as C
import argparse, json, os, random, subprocess, sys, tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"upstream"))
from build import CACHE, PIN

U=C.c_uint64; I=C.c_int; P=C.c_void_p; S=C.c_size_t; CONTEXTS=128


def load(stock,checked,work):
    cc=os.environ.get("CC","cc")
    objs=[]
    for name,flags in (("enc",["-DFFV1_ENCODER_REFERENCE"]),("dec",[])):
        obj=work/("ref-"+name+".o");objs.append(obj)
        subprocess.run([cc,"-I",stock,"-I",stock/"src","-O2","-std=c11","-fPIC",*flags,"-c",HERE/"row_ref.c","-o",obj],check=True)
    subprocess.run([cc,"-shared",*objs,stock/"libavcodec/libavcodec.a",stock/"libavutil/libavutil.a","-lm","-lz","-pthread","-o",work/"ref.so"],check=True)
    link=checked.parent/"link"
    exports=("ffv1_line_put","ffv1_line_get","ffv1_slice_crc","ffv1_slice_tail","ffv1_slice_seal","ffv1_slice_count","ffv1_packet_slice_count","ffv1_packet_slice","ffv1_rice_get")
    subprocess.run([cc,"-O2","-std=c11","-shared","-fPIC",*[link/(x+".c") for x in exports],"-o",work/"checked.so"],check=True)
    ref=C.CDLL(str(work/"ref.so")); lib=C.CDLL(str(work/"checked.so"))
    ref.ffv1_reference_row_put.argtypes=[P]*5+[I,P,I,I,I,I,I,I,C.POINTER(I)]
    ref.ffv1_reference_row_get.argtypes=[P]*4+[I,P,I,I,I,I,I,I,C.POINTER(I)]
    lib.vive_ffv1_line_put.argtypes=[P,S]*6+[U]*6+[C.POINTER(U)]*3
    lib.vive_ffv1_line_get.argtypes=[P,S]*5+[U]*7+[C.POINTER(U)]*3
    lib.vive_ffv1_line_put.restype=lib.vive_ffv1_line_get.restype=C.c_bool
    return ref,lib


def buf(d):return C.create_string_buffer(d,len(d))
def data(v,cell,big):return b''.join((x&((1<<(8*cell))-1)).to_bytes(cell,'big' if big else 'little') for x in v)
def bank(states,big):
    o=bytearray()
    for s in states:
        o+=data([s&0xffffffff],4,big)+data([(s>>32)&65535],2,big)+bytes([(s>>48)&255,s>>56])
    return o
def bankread(b,big):
    d=bytes(b); od='big' if big else 'little'
    return [int.from_bytes(d[i:i+4],od)|(int.from_bytes(d[i+4:i+6],od)<<32)|(d[i+6]<<48)|(d[i+7]<<56) for i in range(0,len(d),8)]
def fields(f,views,words):
    args=[]
    for b in views:args.extend([b,len(b)])
    result=[U(0x687) for _ in range(3)]
    ok=f(*args,*words,*(C.byref(x) for x in result))
    return ok,tuple(x.value for x in result)
def compare(ref,lib):
    wp,rd=lib.vive_ffv1_line_put,lib.vive_ffv1_line_get
    rng=random.Random(0xf1f10); cases=pixels=run_only=0;symbols=0;edges=[]
    for width in range(1,20):
        for test in range(10):
            cell=2 if width<=16 and test%3!=2 else 4
            w=[1,2,3,17,65,121,513,9,47,36][test]; start=test%8; run=(0,3,7,16)[test%4]; mask=(1<<width)-1
            q=[]
            for j,m in enumerate((1,3,9,27,81)):
                q.extend((0 if i==0 or (j>=3 and test%2==0) else m if i<128 else -m) for i in range(256))
            old=[rng.randrange(mask+1) for _ in range(w)]; top=[rng.randrange(mask+1) for _ in range(w)]
            if test in (0,3,4,6): old=[0]*w;top=[0]*w
            if test in (0,4): vals=[0]*w
            elif test==6:vals=[0]*(w-2)+[mask,0]
            elif test==3:vals=[mask if i%8==7 else 0 for i in range(w)]
            else:vals=[rng.randrange(mask+1) for _ in range(w)]
            current=[0,top[0],*vals]; previous=[old[0],*top,top[-1]]; reconstruction=[0,top[0],*old]
            states=[(1<<56)+min(4,1<<width)]*CONTEXTS
            q0=buf(data(q,2,0)); cr0=buf(data(current,cell,0));t0=buf(data(previous,cell,0));old0=buf(data(old,cell,0))
            e0=buf(bytes(bank(states,0))); capacity=w*8+96;wire0=buf(bytes(capacity));r0=I()
            end=ref.ffv1_reference_row_put(cr0,t0,old0,q0,e0,CONTEXTS,wire0,capacity,w,cell,width,start,run,C.byref(r0))
            assert end>=start,(width,test,end)
            dec0=buf(data(reconstruction,cell,0));b0=buf(bytes(bank(states,0)));r1=I()
            used=ref.ffv1_reference_row_get(dec0,t0,q0,b0,CONTEXTS,wire0,end,w,cell,width,start,run,C.byref(r1))
            assert 0<=used<=end,(width,test,used,end)
            wire=bytes(wire0)[:(end+7)//8]
            for big in (0,1):
                q1=buf(data(q,2,big)); top1=buf(data(previous,cell,big)); row1=buf(data(current,cell,big)); old1=buf(data(old,cell,big))
                enc=buf(bytes(bank(states,big))); sink=buf(bytes([255])+bytes(capacity-1))
                ok,(used1,run1,n)=fields(wp,[row1,top1,old1,q1,enc,sink],[w,cell,big,width,start,run])
                assert ok and (used1,run1)==(end,r0.value) and bytes(sink)[:len(wire)]==wire,(width,test,big,'wire',end,used1,run1,r0.value)
                assert bankread(enc,big)==bankread(e0,0),(width,test,big,'encoder states')
                dec=buf(bytes(bank(states,big)));reco=buf(data(reconstruction,cell,big))
                ok,(read,ri,nd)=fields(rd,[reco,top1,q1,dec,buf(wire)],[w,cell,big,width,start,end,run])
                nativevals=[int.from_bytes(bytes(dec0)[i:i+cell],'little') for i in range(0,len(dec0),cell)]
                assert ok and (read,ri,nd)==(end,r0.value,n) and bytes(reco)==data(current,cell,big) and bankread(dec,big)==bankread(e0,0),(width,test,big,'authored')
                if (read,ri)!=(used,r1.value) or bytes(reco)!=data(nativevals,cell,big) or bankread(dec,big)!=bankread(b0,0):
                    assert width>=18 and nativevals!=[x&((1<<(8*cell))-1) for x in current],(width,test,big)
                    edges.append(dict(width=width,test=test,endian=big,stock_consumed=used-start,checked_consumed=read-start))

                cases+=1; pixels+=w; symbols+=n
                if n==0:run_only+=1
    assert len(edges)==2 and all(v['width']==19 and v['test']==5 for v in edges)
    return dict(rows=cases,pixels=pixels,signalled_residuals=symbols,pure_run_rows=run_only,stock_reader_widerow_edges=edges)


def scalar_controls(ref,lib):
    header={}
    for key in (0,1):
        buf=C.create_string_buffer(128)
        n=ref.ffv1_reference_gray0_header(buf,len(buf),key)
        header[key]=buf.raw[:n].hex()
    assert header=={0:"00",1:"f2fc16c606e5c3a22afa57dd82667c34cd9a"}
    raw=bytes.fromhex("1e007cc680078983");state=0x03fefffe00011d3a
    used=I()
    ref.ffv1_reference_residual19.argtypes=[P,I,U,C.POINTER(I)]
    stock=ref.ffv1_reference_residual19(raw,len(raw),state,C.byref(used))
    f=lib.vive_ffv1_rice_get;f.argtypes=[P,S,U,U,U,U]+[C.POINTER(U)]*3;f.restype=C.c_bool
    out=[U(0) for _ in range(3)]
    assert f(raw,len(raw),7,64,19,state,*[C.byref(x) for x in out])
    value=C.c_int64(out[0].value).value
    assert (stock,used.value,value,out[1].value)==(-179401,26,179396,26)
    # The 26th code bit at start offset 7 is physically in the fifth byte.
    # The native 32-bit cache shifts in zero at that position.
    flipped=raw[:4]+bytes([raw[4]^0x80])+raw[5:]
    second=ref.ffv1_reference_residual19(flipped,len(flipped),state,C.byref(used))
    assert f(flipped,len(flipped),7,64,19,state,*[C.byref(x) for x in out])
    other=C.c_int64(out[0].value).value
    assert (second,other,used.value,out[1].value)==(-179401,-179401,26,26)
    return {"canonical_gray0_header_hex":header,"width19_non_byte_aligned":{
        "bytes_hex":raw.hex(),"start_bit":7,"state_hex":f"{state:016x}","authored":179396,
        "stock":stock,"checked":value,"stock_and_checked_bits":26,
        "last_code_bit_cleared":{"bytes_hex":flipped.hex(),"stock":second,"checked":other}}}


def packet_slices(lib):
    count = lib.vive_ffv1_packet_slice_count
    count.argtypes = [P, S, U, U, C.POINTER(U)]
    count.restype = C.c_bool
    extract = lib.vive_ffv1_packet_slice
    extract.argtypes = [P, S, U, U, U, C.POINTER(U), C.POINTER(U)]
    extract.restype = C.c_bool
    cases = 0
    for ec in (0, 1, 2, 3):
        status_crc = bytes(5) if ec else b""
        empty = bytes(3) + status_crc
        short = empty[:-1]
        suffix = b"ab" + bytes.fromhex("000002") + status_crc
        packet = short + suffix
        for src, limit, expected in ((short, 10, 0), (empty, 10, 0), (packet, 10, 1),
                                     (b"x" + empty, 10, 1), (suffix * 3, 2, 2),
                                     (b"abc" + bytes.fromhex("ffffff") + status_crc, 10, 0)):
            n = U(99)
            assert count(src, len(src), ec, limit, C.byref(n)) and n.value == expected
            cases += 1
        for src, index, version, expected in ((packet, 0, 3, (0, len(suffix))),
                                              (packet, 1, 3, (len(short), len(suffix))),
                                              (empty, 0, 3, (0, len(empty))),
                                              (short, 0, 2, (0, len(short))),
                                              (short, 1, 2, None)):
            pos, size = U(99), U(99)
            ok = extract(src, len(src), index, version, ec, C.byref(pos), C.byref(size))
            assert ok == (expected is not None)
            assert (pos.value, size.value) == (expected if ok else (99, 99))
            cases += 1
    return cases


def slices(ref,lib):
    crc=lib.vive_ffv1_slice_crc;crc.argtypes=[P,S,U,U,C.POINTER(U)];crc.restype=C.c_bool
    ref.ffv1_reference_crc.argtypes=[P,S,C.c_uint32];ref.ffv1_reference_crc.restype=C.c_uint32
    tail=lib.vive_ffv1_slice_tail;tail.argtypes=[P,S,U,U,U,U]+[C.POINTER(U)]*3;tail.restype=C.c_bool
    seal=lib.vive_ffv1_slice_seal;seal.argtypes=[P,S,U,U,U,U,U,C.POINTER(U)];seal.restype=C.c_bool
    count=lib.vive_ffv1_slice_count;count.argtypes=[P,S,U,U,U,C.POINTER(U)];count.restype=C.c_bool
    accepts=short=chains=0
    payloads=[bytes((i*173+21)&255 for i in range(n)) for n in (1,2,13,256,1001)]
    for ver in range(5):
        for ec in (0,1,2):
            for seed in (0,0x7a8c4079):
                packet=bytearray()
                for ordinal,raw in enumerate(payloads):
                    tagged=ordinal>0 or ver>2
                    framed=raw+(len(raw).to_bytes(3,"big") if tagged else b"")
                    if ec:
                        framed+=b"\0"
                        c=ref.ffv1_reference_crc(framed,len(framed),seed)^(0x8cd88196 if seed else 0)
                        framed+=c.to_bytes(4,"little")
                    out=buf(raw+bytes(len(framed)-len(raw)));n=U(0x4847)
                    assert seal(out,len(out),len(raw),ordinal,ver,ec,seed,C.byref(n)) and n.value==len(framed)
                    assert bytes(out)==framed
                    sums=U()
                    assert crc(framed,len(framed),len(framed),seed,C.byref(sums))
                    assert sums.value==ref.ffv1_reference_crc(framed,len(framed),seed)
                    whole=bytes(packet)+framed
                    a,b,c=U(),U(),U()
                    assert tail(whole,len(whole),len(whole),ordinal,ver,ec,C.byref(a),C.byref(b),C.byref(c))
                    assert (a.value,b.value,c.value)==(len(packet),len(framed),len(raw))
                    if tagged or ec:
                        truncated=buf(raw+bytes([0xdd])*(len(framed)-len(raw)-1));before=bytes(truncated);n=U(0x4847)
                        assert not seal(truncated,len(truncated),len(raw),ordinal,ver,ec,seed,C.byref(n))
                        assert n.value==0x4847 and bytes(truncated)==before
                        short+=1
                    packet+=framed; accepts+=1
                if ver>=3:
                    number=U(0xb123)
                    assert count(bytes(packet),len(packet),ver,ec,5,C.byref(number)) and number.value==5
                    for broken in (bytes(packet[:-1]),bytes(1)+packet,bytes(packet)):
                        number=U(0xb123);limit=4 if broken==packet else 5
                        assert not count(broken,len(broken),ver,ec,limit,C.byref(number)) and number.value==0xb123
                    chains+=1
    return {"compared_footers":accepts,"preserving_short_sinks":short,"backward_chains":chains,"registered_packet_cases":packet_slices(lib)}


def main():
    p=argparse.ArgumentParser(description="Compare full FFV1 lines, cursors, context banks and footers with pinned native code.")
    p.add_argument("--stock",type=Path,default=CACHE/"ffv1-rows-builtin/stock")
    p.add_argument("--checked",type=Path,default=CACHE/"ffv1-rows-builtin/vive")
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--report",type=Path)
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);ref,lib=load(args.stock.resolve(),args.checked.resolve(),tmp)
        results={"ffmpeg":PIN,"rows":compare(ref,lib),"footers":slices(ref,lib),"controls":scalar_controls(ref,lib)}
        if args.sanitize:
            link=args.checked.resolve().parent/"link"
            names=("ffv1_gray_encode","ffv1_gray_decode","ffv1_slice_tail","ffv1_slice_seal")
            exe=tmp/"guard"
            subprocess.run([os.environ.get("CC","cc"),"-O1","-g","-std=c11","-fsanitize=address,undefined",
                "-fno-sanitize-recover=all","-I",HERE,HERE/"guard.c",*[link/(n+".c") for n in names],"-o",exe],check=True)
            results["asan_ubsan_exact_spans"]=json.loads(subprocess.check_output([exe]))
    body=json.dumps(results,indent=2)+"\n"
    if args.report:args.report.write_text(body)
    else:print(body,end="")


if __name__=="__main__":main()
