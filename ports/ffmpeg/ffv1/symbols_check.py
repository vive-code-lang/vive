"""Compare checked FFV1 Rice symbols/cursors/states to the unmodified native functions."""
import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"upstream"))
from build import CACHE, PIN

WORD, PTR, SIZE = ct.c_uint64, ct.c_void_p, ct.c_size_t
MASK = (1<<64)-1
SENTINELS = (0x3ed911a, 0x234561, 0xdeadbeef)
DEFAULT_STATE = (1<<56)+4


class State(ct.Structure):
    _fields_ = [("error",ct.c_uint32),("drift",ct.c_int16),("bias",ct.c_int8),("count",ct.c_uint8)]

    def packed(self):
        return self.error | ((self.drift&65535)<<32) | ((self.bias&255)<<48) | (self.count<<56)


def signed(n):
    return ct.c_int64(n).value


def compile_pair(stock,checked,tmp):
    cc = os.environ.get("CC","cc")
    symbols = []
    for f, sig in (("ffv1enc.c","static inline void put_vlc_symbol"),("ffv1dec.c","static inline int get_vlc_symbol")):
        native = (stock/"src/libavcodec"/f).read_text()
        start = native.index(sig)
        symbols.append(native[start:native.index("\n}",start)+2])
    (tmp/"stock_symbols.h").write_text("\n".join(symbols))
    ref, gen = tmp/"reference.so", tmp/"checked.so"
    subprocess.run([cc,"-O2","-fPIC","-shared","-std=c11","-I",stock,"-I",stock/"src","-I",tmp,
        HERE/"stock_oracle.c",stock/"libavutil/libavutil.a","-o",ref],check=True)
    link = checked.parent/"link"
    subprocess.run([cc,"-O2","-fPIC","-shared","-std=c11",link/"ffv1_rice_put.c",
                    link/"ffv1_rice_get.c",link/"ffv1_packet_rice_get.c","-o",gen],check=True)
    oracle, funcs = ct.CDLL(str(ref)),ct.CDLL(str(gen))
    oracle.ffv1_reference_put.argtypes = [ct.POINTER(State),ct.c_int,ct.c_int,PTR]
    oracle.ffv1_reference_get.argtypes = [ct.POINTER(State),PTR,ct.c_int,ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_int)]
    funcs.vive_ffv1_rice_put.argtypes = [WORD]*4 + [ct.POINTER(WORD)]*3
    funcs.vive_ffv1_rice_get.argtypes = [PTR,SIZE]+[WORD]*4+[ct.POINTER(WORD)]*3
    funcs.vive_ffv1_packet_rice_get.argtypes = funcs.vive_ffv1_rice_get.argtypes
    funcs.vive_ffv1_packet_rice_get.restype = ct.c_bool
    funcs.vive_ffv1_rice_put.restype = funcs.vive_ffv1_rice_get.restype = ct.c_bool
    return oracle,funcs


def call(fn, args, accept=True):
    out = [WORD(x) for x in SENTINELS]
    success = fn(*args,*(ct.byref(w) for w in out))
    values = tuple(w.value for w in out)
    assert bool(success) == accept,(list(args)[-4:],success,values,accept)
    if not success:
        assert values == SENTINELS
    return values


def physical(wire, n, offset):
    # Lead and trailing bits do not belong to the symbol.
    tail = (-offset-n)%8
    lead = (1<<offset)-1
    word = (((lead<<n)|wire)<<tail) | ((1<<tail)-1)
    return word.to_bytes((offset+n+7)//8,"big")


def independent(funcs):
    # With k=2 these are the first code on each side of the twelve-zero escape.
    for value, wire, length in [(0,4,3),(23,6,14),(-24,7,14),(24,37,20),(-25,38,20)]:
        got = call(funcs.vive_ffv1_rice_put,(value&MASK,8,DEFAULT_STATE,31))
        assert got[:2] == (wire,length),(value,got)
    saturated = [(State(4,-125,-128,64),-127,-128),(State(4,0,127,64),64,127),
                 (State(23,-3,0,128),0,0)]
    for state,value,bias in saturated:
        _,_,out = call(funcs.vive_ffv1_rice_put,(value&MASK,8,state.packed(),31))
        assert ct.c_int8(out>>48).value == bias
    for bits,state in [(0,DEFAULT_STATE),(20,DEFAULT_STATE),(8,0),(8,129<<56)]:
        call(funcs.vive_ffv1_rice_put,(0,bits,state,31),False)
        call(funcs.vive_ffv1_rice_get,(b"\xff",1,0,8,bits,state),False)


def histories(oracle,funcs):
    rng=random.Random(0xf1f1)
    report={}
    for bits in range(1,20):
        bound=1<<(bits-1)
        encoder,decoder=State(min(4,1<<bits),0,0,1),State(min(4,1<<bits),0,0,1)
        count=escapes=rescale=refusals=0
        for i in range(520):
            # Both signs, long low-adaptation runs, endpoints, and escape payloads.
            value = ([0]*40 + [-1,0,1,bound-1,-bound])[i%45] if i<210 else rng.randrange(-bound,bound)
            value = ((value+bound)%(2*bound))-bound
            before=encoder.packed()
            if encoder.count==128:
                rescale+=1
            cbuf=ct.create_string_buffer(64)
            native_n=oracle.ffv1_reference_put(ct.byref(encoder),value,bits,cbuf)
            native_wire=int.from_bytes(cbuf.raw[:(native_n+7)//8],"big") >> ((-native_n)%8)
            wire,n,next_state=call(funcs.vive_ffv1_rice_put,(value&MASK,bits,before,31))
            assert (wire,n,next_state)==(native_wire,native_n,encoder.packed()),(bits,i,value,before)
            if n==12+bits and wire<1<<bits:
                escapes+=1
            offset=i%8
            packed=physical(wire,n,offset)
            used=ct.c_int()
            native_v=oracle.ffv1_reference_get(ct.byref(decoder),packed,len(packed),offset,offset+n,bits,ct.byref(used))
            # Native decoder uses its own live context, independent of the native writer.
            decoded,consumed,after=call(funcs.vive_ffv1_rice_get,(packed,len(packed),offset,offset+n,bits,before))
            assert (signed(decoded),consumed,after)==(native_v,used.value,decoder.packed()),(bits,i)
            assert (native_v,used.value,decoder.packed())==(value,n,encoder.packed()),(bits,i,value,native_v)
            if i%17==0:
                call(funcs.vive_ffv1_rice_put,(value&MASK,bits,before,n-1),False)
                for lost in {1,n}:
                    stop=offset+n-lost
                    call(funcs.vive_ffv1_rice_get,(packed[:(stop+7)//8],(stop+7)//8,offset,stop,bits,before),False)
                call(funcs.vive_ffv1_rice_get,(packed[:-1],len(packed)-1,offset,offset+n,bits,before),False)
                refusals+=4
            count+=1
        report[bits]={"symbols":count,"escape_codes":escapes,"count_128_rescales":rescale,"refusals":refusals}
    # A malformed but physically complete all-zero prefix still goes through the
    # stock escape branch. Starting context k>bits is clamped by the stock reader.
    clamped=0
    for bits in (1,2,8,16,19):
        for offset in range(8):
            state=State(1<<22,-8,-13,1); before=state.packed()
            n=12+bits
            data=physical((1<<bits)-1,n,offset)
            used=ct.c_int()
            native=oracle.ffv1_reference_get(ct.byref(state),data,len(data),offset,offset+n,bits,ct.byref(used))
            v,length,next_state=call(funcs.vive_ffv1_rice_get,(data,len(data),offset,offset+n,bits,before))
            assert (signed(v),length,next_state)==(native,used.value,state.packed())
            clamped+=1
    return report,clamped


def packet_windows(oracle,funcs):
    # The logical slice can end inside a symbol. Younger slices may follow
    # the nominal end in memory; the last slice has zero-filled packet padding.
    cases = 0
    for bits in (1, 8, 12, 16, 19):
        for stop in range(40):
            for start in range(max(0,stop-7),stop+9):
                for suffix in (bytes(8), b"\xff\x83\x06\x11\xdd\x00\xfe\xc6"):
                    data = (b"\x00\x01\x07\x00\xd3"[:(stop+7)//8] + suffix)
                    state=State(1 << bits,-4,7,1)
                    before=state.packed()
                    used=ct.c_int()
                    value=oracle.ffv1_reference_get(ct.byref(state),data,len(data),start,stop,bits,ct.byref(used))
                    got,n,next_state=call(funcs.vive_ffv1_packet_rice_get,(data,len(data),start,stop+8,bits,before))
                    assert (signed(got),n,next_state)==(value,used.value,state.packed()), (bits,start,stop,data)
                    cases+=1
    return cases


def initial_one_bit(oracle,funcs):
    # FFmpeg initializes contexts with sum=4. At width one the writer uses k=2
    # while the reader clamps k to one. Compare each direction independently.
    rows=[]
    for value in (-1,0):
        enc=State(4,0,0,1); dec=State(4,0,0,1)
        raw=ct.create_string_buffer(64); used=ct.c_int()
        n=oracle.ffv1_reference_put(ct.byref(enc),value,1,raw)
        wire=int.from_bytes(raw.raw[:1],"big") >> (8-n)
        assert call(funcs.vive_ffv1_rice_put,(value&MASK,1,DEFAULT_STATE,31))==(wire,n,enc.packed())
        read=oracle.ffv1_reference_get(ct.byref(dec),raw,1,0,n,1,ct.byref(used))
        source=raw.raw[:1]
        assert call(funcs.vive_ffv1_rice_get,(source,1,0,n,1,DEFAULT_STATE))==(read&MASK,used.value,dec.packed())
        assert (n,read,used.value)==(3,0,2)
        rows.append({"input":value,"codeword":wire,"encoded_bits":n,"decoded":read,"consumed_bits":used.value})
    return rows


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,default=CACHE/"ffv1-rice/stock")
    p.add_argument("--checked",type=Path,default=CACHE/"ffv1-rice/vive")
    p.add_argument("--report",type=Path)
    p.add_argument("--sanitize",action="store_true")
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as td:
        oracle,checked=compile_pair(args.stock.resolve(),args.checked.resolve(),Path(td))
        independent(checked)
        rows,clamped=histories(oracle,checked)
        result={"ffmpeg":PIN,"symbol_widths":rows,"decoder_k_clamp_cases":clamped,
                "initial_context_one_bit":initial_one_bit(oracle,checked),
                "registered_packet_windows":packet_windows(oracle,checked)}
        if args.sanitize:
            exe=Path(td)/"guard"
            link=args.checked.resolve().parent/"link"
            subprocess.run([os.environ.get("CC","clang"),"-O1","-g","-std=c11","-fsanitize=address,undefined",
                "-fno-sanitize-recover=all","-I",HERE,HERE/"guard.c",
                link/"ffv1_rice_put.c",link/"ffv1_rice_get.c","-o",exe],check=True)
            result["asan_ubsan_exact_allocations"]=json.loads(subprocess.check_output([exe]))
    data=json.dumps(result,indent=2)+"\n"
    if args.report:args.report.write_text(data)
    else:print(data,end="")


if __name__=="__main__":
    main()
