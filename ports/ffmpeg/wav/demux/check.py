"""Compare registered RIFF WAV headers, original packets and complete decoded streams."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.registered_client import link_client

MAX = 0xffffffff
SAMPLES = ("wav/200828-005.wav", "wav/FLCL_Ending_My-short.wav", "wav/wrong-avg-byterate.wav",
           "smv/clock.smv", "xma2/xma2-multistream-tail.xma", "ac3/diatonis_invisible_order_anfos_ac3-small.wav")


def chunk(tag, body, endian="<", declared=None):
    length = len(body) if declared is None else declared
    return tag + struct.pack(endian + "I", length) + body + bytes(len(body) & 1)


def riff(*chunks, kind=b"RIFF"):
    body = b"WAVE" + b"".join(chunks)
    return kind + struct.pack(">I" if kind == b"RIFX" else "<I", len(body)) + body


def descriptor(tag=1, channels=2, rate=48000, bits=16, block=4, extra=b"", endian="<"):
    return chunk(b"fmt ", struct.pack(endian + "HHIIHH", tag, channels, rate, rate * block, block, bits) + extra, endian)


def wav_cases():
    fmt = descriptor()
    payload = bytes(range(96))
    audio = chunk(b"data", payload)
    yield "plain", riff(fmt, audio)
    yield "odd", riff(chunk(b"JUNK", b"odd"), fmt, audio)
    yield "bad-magic", b"NOT!" + riff(fmt, audio)[4:]
    yield "bad-type", riff(fmt, audio)[:8] + b"AVI " + fmt + audio
    for order in ((audio,fmt),(fmt,audio,fmt),(audio,),(fmt,),(fmt,chunk(b"data",b"")),
                  (fmt, chunk(b"data",payload,declared=MAX))):
        yield "order", riff(*order)
    yield "rifx", riff(descriptor(endian=">"),chunk(b"fact",struct.pack(">I",12),">"),chunk(b"data",payload,">"),kind=b"RIFX")
    for magic in (b"BW64", b"RF64"):
        for size,samples,wire_size in ((96,24,MAX),(96,48,0),(0,0,0),((1<<63)-1,0,MAX),(1<<63,1,MAX),(96,1<<63,MAX)):
            ds = chunk(b"ds64",struct.pack("<QQQI",200,size,samples,0))
            yield magic.decode(), riff(ds,fmt,chunk(b"data",payload,declared=wire_size),kind=magic)
        yield "missing-ds64", riff(fmt,audio,kind=magic)
        yield "short-ds64", riff(chunk(b"ds64",bytes(23)),fmt,audio,kind=magic)
    for version, streams, chans, width in ((3,1,2,36),(4,2,4,48),(4,1,2,44),(4,1,0,44),
                                          (2,1,1,36),(3,1,0,35),(4,2,4,44)):
        xma = bytearray(48)
        xma[:2] = bytes((version,streams))
        struct.pack_into(">I", xma, 12, 48000)
        extension = 8 if version == 4 else 0
        struct.pack_into(">I", xma, 20 + extension, 480)
        for i in range(streams):
            xma[32 + extension + 4*i] = chans
        rec = chunk(b"XMA2", xma[:width])
        for contents in ((rec,audio),(audio,rec),(fmt,rec,rec,audio),(rec,fmt,fmt,audio)):
            yield "xma2", riff(*contents)
    for tag,bits,stride,extra in ((1,32,8,b"\2\0\1\0"),(1,24,8,b""),(2,4,12,bytes(2)),(0x83,0,1,b"")):
        for count in (0,12,24,48,MAX):
            yield "duration", riff(descriptor(tag,2,44100,bits,stride,extra),chunk(b"fact",struct.pack("<I",count)),audio)
    for version,ref,ids,history in ((0,0,bytes(64),b""),(1,1<<63,bytes(64),b"a"),
                                    (1,(1<<64)-1,bytes(range(32))+bytes(32),b"one\r\ntwo"),
                                    (2,19,bytes(range(64)),b"first\0second")):
        fields = ((b"broadcast",256),(b"origin",32),(b"id",32),(b"2026-11-17",10),(b"13:25:41",8))
        bext = b"".join(s.ljust(n,b"\0") for s,n in fields)+struct.pack("<QH",ref,version)+ids+bytes(190)+history
        wire = riff(fmt,chunk(b"bext",bext),audio)
        yield "bext",wire
        for end in (0,255,288,320,330,338,346,348,411,601,603):
            yield "bext-short",wire[:44+end]
    positions = [(7,0),(26,480),(7,720)]
    cues = chunk(b"cue ",struct.pack("<I",len(positions))+b"".join(
        struct.pack("<6I",n,0,0,0,0,sample) for n,sample in positions))
    labels = b"adtl"+b"".join(chunk(b"labl",struct.pack("<I",n)+name+b"\0")
                               for n,name in ((7,b"first"),(26,b"next"),(20,b"skip"),(7,b"x"*600)))
    info = chunk(b"LIST",b"INFO"+chunk(b"INAM",b"original\0"))
    for tail in ((cues,chunk(b"list",labels)),(chunk(b"LIST",labels),cues),(cues,info),
                 (cues,chunk(b"LIST",b"adtl"+chunk(b"labl",b"x"))),(chunk(b"LIST",b"xx"),),
                 (chunk(b"cue ",struct.pack("<I",MAX)),)):
        yield "chapters",riff(fmt,audio,*tail)
    text=b"\x03title"
    frame=b"TIT2"+struct.pack(">I",len(text))+bytes(2)+text
    tag=b"ID3\x03\0\0"+bytes((0,0,0,len(frame)))+frame
    yield "id3",riff(fmt,audio,chunk(b"id3 ",tag),chunk(b"ID3 ",b"bad"))
    for frames,block,version in ((1,12,b"0200"),(65536,12,b"0200"),(65537,12,b"0200"),
                                 (1,0,b"0200"),(1,12,b"0199")):
        body=b"\0"+b"".join(v.to_bytes(3,"little") for v in (16,12,7,0,block,25,3,0,0,frames))
        smv=b"SMV0"+version+body
        yield "smv",riff(fmt,audio,smv)
        yield "no-fmt-smv",riff(smv,fmt,audio)


def corpus():
    for name, wave in wav_cases():
        for seekable,step,start in ((1,6,0),(1,37,1),(0,11,0)):
            raw = bytes(start) + wave
            yield (name,seekable,step,start), struct.pack("<7I",len(raw),step,MAX,MAX,MAX,
                                                        seekable,start)+raw
        if name in ("plain", "duration"):
            # Native size and warning callbacks can update stream geometry
            # while the header is deciding which sample count to keep.
            for flags in (3, *(1 | (n << 8) for n in range(1, 9))):
                yield (name,"layout",flags), struct.pack("<7I",len(wave),7,MAX,MAX,MAX,flags,0)+wave
        if name in ("bext","xma2","chapters","smv","RF64","plain"):
            for stop,mark,limit in ((23,MAX,MAX),(67,MAX,MAX),(MAX,8,1),(MAX,48,512),
                                    (MAX,338,24),(MAX,605,4)):
                yield (name,stop,mark,limit), struct.pack("<7I",len(wave),7,stop,mark,limit,1,0)+wave


def check(stock, candidate, out, objects, samples):
    out.mkdir(exist_ok=True,parents=True)
    builds = [(stock,()),(stock if objects else candidate, objects)]
    programs = [link_client(build, HERE/"probe.c", out/(arm+"-reader"), parts)
                for arm,(build,parts) in zip(("stock","surface"),builds)]
    cases = list(corpus())
    wire = b"".join(buf for _,buf in cases)
    logs = []
    for program in programs:
        with tempfile.TemporaryFile() as source, tempfile.TemporaryFile() as output:
            source.write(wire)
            source.seek(0)
            subprocess.run([program], stdin=source, stdout=output, check=True)
            output.seek(0)
            traces = output.read().split(b"case ")[1:]
        if len(traces) != len(cases):
            raise ValueError((program,len(traces),len(cases)))
        logs.append(traces)
    for (label,_),a,b in zip(cases,*logs,strict=True):
        if a != b:
            for arm,trace in (("stock",a),("surface",b)):
                (out/(arm+".trace")).write_bytes(trace)
            raise ValueError((label,out))
    print(f"{len(cases)} registered RIFF/WAV header, AVIO and allocation histories matched")
    if samples:
        media(stock,candidate,samples)


def media(stock,candidate,samples):
    count = 0
    for name in SAMPLES:
        path=samples/name
        for block in (0,521):
            src = ["-blocksize",str(block),"-i","pipe:0"] if block else ["-i",path]
            views=[("ffprobe",["-show_data","-show_streams","-show_format","-show_chapters","-show_packets","-of","json"]),
                   ("ffmpeg",["-map","0:a:0","-f","s32le","pipe:1"])]
            if name.startswith("smv/"):
                views.append(("ffmpeg",["-map","0:v:0","-threads","1","-f","rawvideo","pipe:1"]))
            for prog,args in views:
                rows=[]
                for build in (stock,candidate):
                    with path.open("rb") as f:
                        row=subprocess.run([build/prog,"-v","error",*src,*args],stdin=f,capture_output=True)
                    rows.append((row.returncode,row.stdout))
                if rows[0]!=rows[1] or rows[0][0]<0 or (not block and rows[0][0]):
                    raise ValueError((path,block,prog,[x[0] for x in rows],[len(x[1]) for x in rows]))
                count+=1
    print(f"{len(SAMPLES)} original FATE files and {count} file/pipe stream, packet and decode comparisons matched")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("candidate",type=Path)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--samples",type=Path)
    p.add_argument("--object",type=Path,action="append",default=[])
    args=p.parse_args()
    check(args.stock.resolve(),args.candidate.resolve(),args.out.resolve(),
          [x.resolve() for x in args.object],args.samples.resolve() if args.samples else None)
