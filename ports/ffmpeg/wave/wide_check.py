"""Exercise strict RIFF/RIFX/RF64/BW64 and the pinned FFmpeg-compatible command profile."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes as C
import json
import mmap
import os
from pathlib import Path
import platform
import select
import struct
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
PORT = HERE.parent
ROOT = PORT.parents[1]
MAX = 0xffffffffffffffff
NAMES = {8:"u8",16:"s16le",24:"s24le",32:"s32le"}
EXPORTS = {
    "wav_container": ("wav_demux_info wav_ffmpeg_info wav_ffmpeg_pipe_info wav_ffmpeg_audio_info wav_container_start wav_ds64_size "
                      "wav_ds64 wav_validate_table wav_table_done wav_stream_step wav_wire_audio wav_rifx_format wav_swap_pcm"),
    "wav_wide_mux": "wav_rf64_header wav_ffmpeg_header wav_rifx_header wav_ffmpeg_pad",
    "wav": "wav_format_layout", "wav_stream":"wav_stream_frames", "wav_pcm":"wav_pcm_convert",
}


def run(argv, data=None):
    return subprocess.run(argv,input=data,capture_output=True)


def success(argv,data=None):
    result = run(argv,data)
    if result.returncode:
        raise RuntimeError(f"{argv[0]} exited {result.returncode}: {result.stderr.decode(errors='replace')}")
    return result.stdout


def build(native,source,root,cc,tmp):
    def emit(pair):
        module,name = pair
        out=tmp/(name+".c")
        out.write_bytes(success([native,"export",source/(module+".vive"),name,"vive_"+name]))
        return out
    with ThreadPoolExecutor(4) as pool:
        sources=list(pool.map(emit,[(k,n) for k,v in EXPORTS.items() for n in v.split()]))
    args=[cc,"-std=c11","-I",root/"core/runtime","-I",source,"-I",root/"ports/ffmpeg"]
    success([*args,"-O2","-fPIC","-shared",*sources,"-o",tmp/"wave.so"])
    probe = tmp/"probe"
    success([*args,"-O1","-fsanitize=address,undefined","-fno-sanitize-recover=all",*sources,
             source/"wav_stream.c",HERE/"stream_probe.c","-o",probe])
    return C.CDLL(str(tmp/"wave.so")),probe


def bind(lib,name,args):
    call=getattr(lib,"vive_"+name)
    call.argtypes,call.restype=args,C.c_bool
    return call


P=C.c_void_p
Z=C.c_size_t
W=C.c_uint64
O=C.POINTER(W)


def info(lib,buf,n,profile):
    vals=[W(0xabcd) for _ in range(8)]
    fn=bind(lib,profile,[P,Z]+[O]*8)
    ok=fn(buf,n,*(C.byref(val) for val in vals))
    if not ok:
        assert all(v.value==0xabcd for v in vals)
        return None
    return tuple(v.value for v in vals)


def header(lib,proc,mode,ch,hz,bits,mask,n):
    out=C.create_string_buffer(128);w=W(77)
    if proc=="wav_rifx_header":
        fn=bind(lib,proc,[P,Z]+[W]*4+[O]);args=(ch,hz,bits,n)
    else:
        fn=bind(lib,proc,[P,Z]+[W]*6+[O]);args=(mode,ch,hz,bits,mask,n)
    assert fn(out,len(out),*args,C.byref(w))
    return out.raw[:w.value]


def swap(lib,raw,bits):
    dst=C.create_string_buffer(len(raw));n=W()
    fn=bind(lib,"wav_swap_pcm",[P,Z,P,Z,W,O])
    assert fn(raw,len(raw),dst,len(dst),bits,C.byref(n)) and n.value==len(raw)
    return dst.raw


def pcm(bits,ch,frames,order="little"):
    # Include negative/high-half data and distinct low bytes to expose endianness.
    words=(1,0x7f,0x99,0x12ab,0x34789b,0x81234567,0x7fffffff,0xffffffff)
    return b"".join((words[i%len(words)] & ((1<<bits)-1)).to_bytes(bits//8,order) for i in range(ch*frames))


def fmt(ch,bits,hz=8000,endian="<"):
    w=bits//8
    return struct.pack(endian+"HHIIHH",1,ch,hz,hz*ch*w,ch*w,bits)


def chunk(tag,data,declared=None,endian="<"):
    return tag+struct.pack(endian+"I",len(data) if declared is None else declared)+data+bytes(len(data)&1)


def wide(tag,body,data_size,frames,entries=(),riff_size=None):
    table=b"".join(k+struct.pack("<Q",n) for k,n in entries)
    # RIFF size excludes the first 8 bytes, including the ds64 chunk itself.
    total=40+len(table)+len(body) if riff_size is None else riff_size
    ds=struct.pack("<QQQI",total,data_size,frames,len(entries))+table
    return tag+b"\xff"*4+b"WAVE"+chunk(b"ds64",ds)+body


def source_cmd(ffmpeg,bits,ch,hz,mode,dest):
    n=NAMES[bits]
    return [ffmpeg,"-y","-v","error","-f",n,"-ac",str(ch),"-ar",str(hz),"-i","-","-c:a","pcm_"+n,
            "-bitexact","-rf64",mode,"-f","wav",dest]


def stock_pcm(ffmpeg,wire,source):
    return run([ffmpeg,"-v","error","-f","wav","-i",source,"-f","s32le","-"],
               wire if source=="-" else None)


def canonical_s32(raw,bits,order="little"):
    w=bits//8
    result=[]
    for i in range(0,len(raw),w):
        x=int.from_bytes(raw[i:i+w],order)
        if bits==8: x ^= 128
        result.append((x << (32-bits)).to_bytes(4,"little"))
    return b"".join(result)


def mux_matrix(lib,stock,tmp):
    cases=[]
    for bits in NAMES:
        for ch in (1,2):
            mask=4 if ch==1 else 3
            for frames in (0,3,4):
                raw=pcm(bits,ch,frames)
                for mode,flag in ((1,"always"),(2,"auto")):
                    for pipe in (False,True):
                        path=tmp/"mux.wav"; dest="-" if pipe else path
                        data=success(source_cmd(stock,bits,ch,8000,flag,dest),raw)
                        wire=data if pipe else path.read_bytes()
                        expected=header(lib,"wav_ffmpeg_header",mode,ch,8000,bits,mask,MAX if pipe else len(raw))
                        assert expected+raw+bytes((len(raw)&1) if not pipe else 0)==wire,(bits,ch,frames,flag,pipe)
                        cases.append((bits,ch,frames,flag,pipe))
    return len(cases)


def decoding(lib,stock,tap,tmp,cli):
    records=[]
    for bits in NAMES:
        for frames in (0,3,4):
            raw=pcm(bits,1,frames); truthful=canonical_s32(raw,bits)
            for pipe in (False,True):
                path=tmp/"in.wav";dest="-" if pipe else path
                generated=success(source_cmd(stock,bits,1,8000,"always",dest),raw)
                wire=generated if pipe else path.read_bytes()
                path.write_bytes(wire)
                ref=stock_pcm(stock,wire,path)
                ref_pipe=stock_pcm(stock,wire,"-")
                strict=info(lib,wire,len(wire),"wav_demux_info")
                file=info(lib,wire,len(wire),"wav_ffmpeg_info")
                piped=info(lib,wire,len(wire),"wav_ffmpeg_pipe_info")
                audio=info(lib,wire,len(wire),"wav_ffmpeg_audio_info")
                assert strict and strict[6]==len(raw) and strict[-1]==0
                assert file==piped and bool(audio)==(ref.returncode==0)==(ref_pipe.returncode==0)
                assert ref.stdout==ref_pipe.stdout
                if audio:
                    out=wire[audio[5]:audio[5]+audio[6]]
                    assert canonical_s32(out,bits)==ref.stdout
                if file:
                    packet=success([stock.with_name("ffprobe"),"-v","error","-show_entries","packet=size",
                                    "-of","csv=p=0",path])
                    assert sum(map(int,packet.split()))==file[6]
                for mode,good,out in (("strict",True,truthful),("stock",ref_pipe.returncode==0,ref_pipe.stdout)):
                    r=run([tap,mode],wire)
                    assert (r.returncode==0)==good and r.stdout==out,(bits,frames,pipe,mode,r.stderr)
                if cli:
                    for source,control in ((path,ref),("-",ref_pipe)):
                        r=run([cli,"-f","wav","-i",source,"-f","s32le","-"],wire if source=="-" else None)
                        assert (r.returncode==0)==(control.returncode==0) and r.stdout==control.stdout
                records.append(dict(bits=bits,frames=frames,generated_on_pipe=pipe,
                                    strict_s32_bytes=len(truthful),stock_exit=ref.returncode,stock_s32_bytes=len(ref.stdout)))
    return records



def strict_headers(lib,stock):
    cases=[]
    for tag,kind in ((b"RF64",1),(b"BW64",2)):
        for bits in NAMES:
            for n in (0,3,4):
                raw=pcm(bits,1,n)
                fields=fmt(1,bits)
                if bits>16:
                    fields=struct.pack("<H",65534)+fields[2:]+struct.pack("<HHI",22,bits,4)+bytes.fromhex("0100000000001000800000aa00389b71")
                audio=chunk(b"data",raw,0xffffffff)
                expected=wide(tag,chunk(b"fmt ",fields)+audio,len(raw),n if kind==1 else 0)
                generated=header(lib,"wav_rf64_header",kind,1,8000,bits,4,len(raw))+raw+bytes(len(raw)&1)
                assert generated==expected,(tag,bits,n)
                strict=info(lib,generated,len(generated),"wav_demux_info")
                assert strict and strict[6]==len(raw)
                actual=stock_pcm(stock,generated,"-")
                assert actual.returncode==0 and actual.stdout==canonical_s32(raw,bits)
                cases.append((tag.decode(),bits,n))
    return len(cases)


def cli_mux_modes(cli,stock,tmp):
    checks=0
    cases=[(name,name,bits,1,8000,3) for bits,name in NAMES.items()]
    cases.extend((("s24le","s24le",24,6,96000,3),("s16le","alaw",16,1,8000,3),
                  ("s16le","mulaw",16,2,96000,0),("s16le","mulaw",16,2,96000,3)))
    for source,codec,bits,channels,rate,frames in cases:
        raw=pcm(bits,channels,frames)
        for flag in ("never","auto","always"):
            for pipe in (False,True):
                target=tmp/"cli-mode.wav"; target.unlink(missing_ok=True)
                stock_dest="-" if pipe else tmp/"stock-mode.wav"
                args=["-y","-v","error","-f",source,"-ar",str(rate),"-ac",str(channels),
                      "-i","-","-c:a","pcm_"+codec,"-bitexact","-rf64",flag,"-f","wav"]
                expected=success([stock,*args,stock_dest],raw)
                if not pipe:expected=stock_dest.read_bytes()
                actual=success([cli,*args,"-" if pipe else target],raw)
                assert (actual if pipe else target.read_bytes())==expected,(source,codec,channels,flag,pipe)
                checks+=1
    return checks

def tables(lib,stock,tap,tmp,cli):
    data=pcm(16,1,3)
    fmt_chunk=chunk(b"fmt ",fmt(1,16))
    aux=chunk(b"axml",b"abc",0xffffffff)+chunk(b"JUNK",b"four",0xffffffff)+chunk(b"axml",b"seven",0xffffffff)
    body=fmt_chunk+aux+chunk(b"data",data,0xffffffff)
    order=((b"JUNK",4),(b"axml",3),(b"axml",5))
    sparse_notes={}
    for tag in (b"RF64",b"BW64"):
        wire=wide(tag,body,len(data),3,order)
        strict=info(lib,wire,len(wire),"wav_demux_info")
        assert strict and wire[strict[5]:strict[5]+strict[6]]==data
        assert success([tap,"strict"],wire)==canonical_s32(data,16)
        # Stock skips the 32-bit sentinel and never finds the small data chunk.
        ref=stock_pcm(stock,wire,"-")
        got=run([tap,"stock"],wire)
        assert (got.returncode==0)==(ref.returncode==0) and got.stdout==ref.stdout

        # A genuine >4-GiB ancillary chunk, materializing only the header
        # and the two PCM samples beyond the sparse hole.
        n=(1<<32)+32
        ds=struct.pack("<QQQI",0,n,3,1)+b"JUNK"+struct.pack("<Q",n)
        prefix=tag+b"\xff"*4+b"WAVE"+chunk(b"ds64",ds)+fmt_chunk+b"JUNK"+b"\xff"*4
        off=len(prefix)+n+8
        total=off+len(data)
        prefix=bytearray(prefix)
        struct.pack_into("<QQ",prefix,20,total-8,len(data))
        path=tmp/(tag.decode()+".sparse")
        with path.open("wb") as f:
            f.write(prefix)
            f.seek(off-8)
            f.write(chunk(b"data",data,0xffffffff))
        with path.open("rb") as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_COPY) as view:
            first=C.c_ubyte.from_buffer(view)
            got=info(lib,C.addressof(first),len(view),"wav_demux_info")
            assert got and got[5:7]==(off,len(data)) and view[off:total]==data
            stock_info=info(lib,C.addressof(first),len(view),"wav_ffmpeg_info")
            assert stock_info and stock_info[5:7]==(off,len(data))
            del first
        observed=run([stock,"-v","error","-f","wav","-i",path,"-frames:a","1","-f","s16le","-"])
        sparse_notes[tag.decode()]={"logical_bytes":total,"disk_blocks_512":path.stat().st_blocks,
                                    "data_offset":off,"stock_exit":observed.returncode,"stock_pcm_bytes":len(observed.stdout)}
        assert observed.returncode==0 and observed.stdout==data
        if cli:
            decoded=success([cli,"-f","wav","-i",path,"-f","s16le","-"])
            assert decoded==observed.stdout
            sparse_notes[tag.decode()]["public_cli_pcm_bytes"]=len(decoded)
        assert path.stat().st_blocks*512 < 1024*1024
    # Cross a complete 64-bit seen bitmap and revisit the same tag.
    rows=[(b"axml",i%5+1) for i in range(70)]
    children=b"".join(chunk(k,bytes(n),0xffffffff) for k,n in rows)
    many=wide(b"RF64",fmt_chunk+children+chunk(b"data",data,0xffffffff),len(data),3,rows)
    last=info(lib,many,len(many),"wav_demux_info")
    assert last and many[last[5]:last[5]+last[6]]==data and success([tap,"strict"],many)==canonical_s32(data,16)
    # Finite data before fmt is discoverable in a seekable stream, but the
    # pinned demuxer cannot seek back to recover it from a pipe.
    reverse=wide(b"RF64",chunk(b"data",data,0xffffffff)+fmt_chunk,len(data),3)
    assert info(lib,reverse,len(reverse),"wav_demux_info")
    assert info(lib,reverse,len(reverse),"wav_ffmpeg_info")
    assert not info(lib,reverse,len(reverse),"wav_ffmpeg_pipe_info")
    assert run([tap,"stock"],reverse).returncode and success([tap,"strict"],reverse)==canonical_s32(data,16)
    return sparse_notes


def rifx(lib,stock,tap,tmp,cli):
    cases=[]
    for bits in NAMES:
        for ch in (1,2,6):
            raw=pcm(bits,ch,3,"big"); canonical=pcm(bits,ch,3)
            head=header(lib,"wav_rifx_header",0,ch,8000,bits,0,len(raw))
            wire=head+raw+bytes(len(raw)&1)
            expected=b"RIFX"+struct.pack(">I",len(wire)-8)+b"WAVE"+chunk(b"fmt ",fmt(ch,bits,endian=">"),endian=">")+chunk(b"data",raw,endian=">")
            assert wire==expected and swap(lib,raw,bits)==canonical and swap(lib,canonical,bits)==raw
            truth=info(lib,wire,len(wire),"wav_demux_info");stock_meta=info(lib,wire,len(wire),"wav_ffmpeg_info")
            assert truth[-3:]==(44,len(raw),1) and stock_meta[-3:]==(44,len(raw),0)
            ref=stock_pcm(stock,wire,"-")
            assert success([tap,"strict"],wire)==canonical_s32(canonical,bits)
            assert ref.returncode==0 and success([tap,"stock"],wire)==ref.stdout==canonical_s32(raw,bits)
            if cli:
                assert success([cli,"-f","wav","-i","-","-f","s32le","-"],wire)==ref.stdout
                path=tmp/"test.rifx";path.write_bytes(wire)
                assert success([cli,"-f","wav","-i",path,"-f","s32le","-"])==ref.stdout
            cases.append((bits,ch))
    return len(cases)


def malformed(lib,tap):
    d=pcm(16,1,3)
    fmt_chunk=chunk(b"fmt ",fmt(1,16))
    audio=chunk(b"data",d,0xffffffff)
    template=wide(b"RF64",fmt_chunk+audio,len(d),3)
    def splice(raw,at,new):return raw[:at]+new+raw[at+len(new):]
    cases={
        "missing ds64":splice(template,12,b"JUNK"),
        "short ds64":splice(template,16,struct.pack("<I",21)),
        "truncated table":splice(template,44,struct.pack("<I",1)),
        "riff beyond physical end":splice(template,20,struct.pack("<Q",len(template)+7)),
        "data beyond riff":splice(template,28,struct.pack("<Q",1<<43)),
        "missing extended ID":wide(b"RF64",fmt_chunk+chunk(b"axml",b"abc",0xffffffff)+audio,len(d),3),
        "unused extended entry":wide(b"BW64",fmt_chunk+audio,len(d),3,((b"axml",4),)),
        "invalid table ID":wide(b"BW64",fmt_chunk+audio,len(d),3,((bytes(4),4),)),
        "invalid table size":wide(b"RF64",fmt_chunk+audio,len(d),3,((b"axml",1<<63),)),
        "duplicate ds64":wide(b"RF64",fmt_chunk+chunk(b"ds64",bytes(28))+audio,len(d),3),
        "partial sample":wide(b"BW64",fmt_chunk+chunk(b"data",b"abc",0xffffffff),3,0),
    }
    for label,bad in cases.items():
        assert not info(lib,bad,len(bad),"wav_demux_info"),label
        assert run([tap,"strict"],bad).returncode,label
    empty=wide(b"BW64",fmt_chunk+chunk(b"data",b"",0xffffffff),0,MAX)
    assert info(lib,empty,len(empty),"wav_demux_info")[6]==0
    assert info(lib,empty,len(empty),"wav_ffmpeg_info") is None
    return list(cases)


def live(lib,stock,tap):
    d=pcm(24,2,1)
    header0=header(lib,"wav_rf64_header",1,2,8000,24,3,MAX)
    strict_pcm=canonical_s32(d,24)
    with subprocess.Popen([tap,"strict"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,bufsize=0) as reader:
        reader.stdin.write(header0+d[:-1])
        assert not select.select([reader.stdout],[],[],.05)[0]
        reader.stdin.write(d[-1:])
        assert select.select([reader.stdout],[],[],5)[0] and reader.stdout.read(8)==strict_pcm
        reader.stdin.write(d[:1]);reader.stdin.close()
        assert reader.stdout.read()==b"" and reader.wait(timeout=5)!=0
    default=[]
    for argv in ([tap,"stock"],[stock,"-v","error","-f","wav","-i","-","-f","s32le","-"]):
        with subprocess.Popen(argv,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,bufsize=0) as reader:
            reader.stdin.write(header0+d)
            assert not select.select([reader.stdout],[],[],.1)[0] and reader.poll() is None
            reader.stdin.close()
            assert reader.stdout.read()==b"" and reader.wait(timeout=5)==0
            default.append(0)
    return {"strict_s32_frame_before_eof":8,"strict_partial_tail_refused":True,"default_and_stock_pcm_bytes":default}




def compatibility(lib,stock,tap,tmp,cli):
    raw=pcm(16,2,5)
    fmt_chunk=chunk(b"fmt ",fmt(2,16))
    valid=wide(b"RF64",fmt_chunk+chunk(b"data",raw,0xffffffff),len(raw),5)
    at=valid.index(b"data")+8
    def field(pos,fmt,n):
        return valid[:pos]+struct.pack(fmt,n)+valid[pos+struct.calcsize(fmt):]
    variants={
        "riff size too small":field(20,"<Q",1),"riff size too big":field(20,"<Q",1<<40),
        "data larger than physical end":field(28,"<Q",1<<40),"zero data size":field(28,"<Q",0),
        "table count exceeds chunk":field(44,"<I",1),"non-sentinel header":field(4,"<I",40),
        "data32 ignored":field(at-4,"<I",4),"count ignored":field(36,"<Q",1),
        "truncated complete frame":valid[:at+8],"truncated partial tail":valid[:at+7],
        "only half frame":valid[:at+2],"no payload":valid[:at],
    }
    observed=[]
    for name,wire in variants.items():
        path=tmp/"changed.wav";path.write_bytes(wire)
        encoded=info(lib,wire,len(wire),"wav_ffmpeg_info")
        audio=info(lib,wire,len(wire),"wav_ffmpeg_audio_info")
        assert encoded==info(lib,wire,len(wire),"wav_ffmpeg_pipe_info") and encoded
        probe=success([stock.with_name("ffprobe"),"-v","error","-show_entries","packet=size","-of","csv=p=0",path])
        assert sum(map(int,probe.split()))==encoded[6],name
        for source in (path,"-"):
            ref=stock_pcm(stock,wire,source)
            expected=wire[audio[5]:audio[5]+audio[6]] if audio else b""
            assert (ref.returncode==0)==bool(audio) and ref.stdout==canonical_s32(expected,16),name
            got=run([tap,"stock"],wire)
            assert (got.returncode==0)==(ref.returncode==0) and got.stdout==ref.stdout,(name,got.stderr)
            if cli:
                app=run([cli,"-f","wav","-i",source,"-f","s32le","-"],wire if source=="-" else None)
                assert (app.returncode==0)==(ref.returncode==0) and app.stdout==ref.stdout,name
        observed.append(dict(case=name,wire_bytes=encoded[6],stock_decode_exit=ref.returncode,decoded_bytes=len(ref.stdout)))
    return observed

def large_mux(lib,root,stock_build,cc,tmp):
    import sys
    sys.path.insert(0,str(root/"ports/ffmpeg/upstream"))
    from avclient import client_link
    command=client_link(stock_build)
    at=command.index("ffprobe_g")
    command[0]=cc;command[at]=tmp/"large-stock"
    command[at+1:at+1]=["-I",str(stock_build),"-I",str((stock_build/"src").resolve()),str(HERE/"large_stock.c")]
    subprocess.run(command,cwd=stock_build,check=True)
    records=[]
    padding=bind(lib,"wav_ffmpeg_pad",[W,O])
    for mode,flag in ((0,"never"),(1,"always"),(2,"auto")):
        for n in (2**32-74,2**32-73,2**32-1,2**32,2**32+1):
            stock=run([tmp/"large-stock",flag,str(n)])
            assert stock.returncode==0,stock.stderr
            size=int(stock.stderr.splitlines()[-1])
            emitted=header(lib,"wav_ffmpeg_header",mode,1,8000,8,4,n)
            assert stock.stdout[:len(emitted)]==emitted,(flag,n,stock.stdout.hex(),emitted.hex())
            pad=W(99)
            assert padding(n,C.byref(pad)) and len(emitted)+n+pad.value==size
            records.append(dict(mode=flag,samples=n,container=emitted[:4].decode(),
                                physical_size=size,physical_pad=pad.value))
    # A real FFmpeg RF64 frame may end on an odd >32-bit data size without a pad.
    # The file is sparse, so the parser needs to touch only the header.
    n=2**32+1
    h=header(lib,"wav_ffmpeg_header",1,1,8000,8,4,n)
    path=tmp/"odd-large.rf64"
    with path.open("wb") as f:f.write(h); f.truncate(len(h)+n)
    with path.open("rb") as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_COPY) as view:
        first=C.c_ubyte.from_buffer(view)
        assert info(lib,C.addressof(first),len(view),"wav_ffmpeg_info")[5:7]==(len(h),n)
        assert info(lib,C.addressof(first),len(view),"wav_demux_info") is None
        del first
    return records


def guards(lib):
    marker=0x9e
    for proc,mode,ch,bits,mask,n,cap in [
        ("wav_rf64_header",0,1,24,4,9,104),
        ("wav_rf64_header",1,2,24,3,9,104),
        ("wav_rf64_header",2,2,24,4,12,104),
        ("wav_ffmpeg_header",2,2,24,3,12,103),
        ("wav_ffmpeg_header",1,1,8,4,0x7fffffffffffffff,104)]:
        buf=C.create_string_buffer(bytes([marker])*106,106);w=W(77)
        fn=bind(lib,proc,[P,Z]+[W]*6+[O])
        assert not fn(buf,cap,mode,ch,8000,bits,mask,n,C.byref(w))
        assert buf.raw==bytes([marker])*106 and w.value==77
    return 5


def large_cli(cli,stock,tmp):
    # Exercise the real named-file writers past both 32-bit size fields.
    n=2**32+1
    source=tmp/"wide.u8"
    with source.open("wb") as f:
        f.write(b"\x37")
        f.seek(n//2);f.write(b"\xca")
        f.seek(n-1);f.write(b"\x79")
    ours,reference=tmp/"large-vive.wav",tmp/"large-stock.wav"
    args=["-y","-v","error","-f","u8","-ar","8000","-ac","1","-i",source,
          "-c:a","pcm_u8","-bitexact","-rf64","auto","-f","wav"]
    success([cli,*args,ours])
    success([stock,*args,reference])
    assert reference.stat().st_size==ours.stat().st_size==80+n
    with ours.open("rb") as f,reference.open("rb") as g:
        header=f.read(80)
        assert header==g.read(80) and header[:4]==b"RF64"
        assert struct.unpack_from("<QQQ",header,20)==(n+72,n,n)
        while True:
            a=f.read(4*1024*1024)
            assert a==g.read(4*1024*1024)
            if not a:break
    return {"mode":"auto","format":"u8","input_bytes":n,"output_bytes":ours.stat().st_size,
            "identical_bytes":ours.stat().st_size}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root",type=Path,default=ROOT,help="repository root for Core runtime/host headers")
    p.add_argument("--source",type=Path,default=PORT,help="WAVE module and adapter directory")
    p.add_argument("--native-c",type=Path,required=True)
    p.add_argument("--reference",type=Path,required=True)
    p.add_argument("--cli",type=Path)
    p.add_argument("--large-cli",action="store_true",help="compare complete 4-GiB+ named WAV outputs (9 GB temporary disk)")
    p.add_argument("--compiler-revision",help="source revision of the supplied nativeC build, when known")
    p.add_argument("--reference-revision",help="source revision of the supplied FFmpeg build, when known")
    p.add_argument("--stock-build",type=Path,help="link a seekable counting sink to this pinned libavformat build")
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--report",type=Path)
    a=p.parse_args();stock=a.reference.resolve();banner=success([stock,"-version"]).decode().splitlines()[0]
    if a.large_cli and not a.cli:p.error("--large-cli requires --cli")
    assert banner.startswith("ffmpeg version 8.1.1 ")
    with tempfile.TemporaryDirectory(prefix="vive-wide-wave-") as d:
        tmp=Path(d);lib,tap=build(a.native_c.resolve(),a.source.resolve(),a.root.resolve(),a.cc,tmp)
        cli=a.cli.resolve() if a.cli else None
        report={"host":f"{platform.system()} {platform.machine()}","stock":banner,
                "whole_rf64_mux_matches":mux_matrix(lib,stock,tmp),"strict_rf64_bw64_headers":strict_headers(lib,stock),
                "stock_rf64":decoding(lib,stock,tap,tmp,cli),
                "sparse_table":tables(lib,stock,tap,tmp,cli),"rifx_cases":rifx(lib,stock,tap,tmp,cli),
                "strict_refusals":malformed(lib,tap),"guarded_writes":guards(lib),
                "stock_malformed":compatibility(lib,stock,tap,tmp,cli),
                "live":live(lib,stock,tap),"public_cli":bool(cli)}
        if a.compiler_revision: report["checked_compiler_revision"]=a.compiler_revision
        if a.reference_revision: report["reference_revision"]=a.reference_revision
        if cli:
            report["public_cli_mux_matches"]=cli_mux_modes(cli,stock,tmp)
        if a.large_cli:
            report["public_large_output"]=large_cli(cli,stock,tmp)
        if a.stock_build:
            report["large_registered_mux"]=large_mux(lib,a.root.resolve(),a.stock_build.resolve(),a.cc,tmp)
    if a.report:a.report.write_text(json.dumps(report,indent=2)+"\n")
    print(f"{report['whole_rf64_mux_matches']} exact RF64/auto outputs; {len(report['stock_rf64'])} "
          f"stock/strict real RF64 cases; {report['rifx_cases']} RIFX cases; "
          f"{len(report['strict_refusals'])} refusals; two real >4-GiB sparse tables; live strict/stock pipe passed")


if __name__=="__main__":
    main()
