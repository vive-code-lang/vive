"""Exercise Matroska compressed blocks, header-strip settings and short streams."""
import argparse
import bz2
import json
from pathlib import Path
import struct
import sys
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.blocks.media import dump_bytes
from matroska.check import block, cluster, element, uint
from matroska.lacing.check import observe


def document(algorithm, settings, packet, *, encoding=None, private=b""):
    h = element(0x1a45dfa3, element(0x4282, b"matroska"))
    info = element(0x1549a966, uint(0x2ad7b1,1000000))
    compression = uint(0x4254,algorithm) + element(0x4255,settings)
    track = uint(0xd7,1) + uint(0x73c5,53) + uint(0x83,2) + element(0x86,b"A_PCM/INT/LIT")
    track += element(0xe1, uint(0x9f,1) + element(0xb5,struct.pack(">d",8000)) + uint(0x6264,16))
    if private:
        track += element(0x63a2, private)
    if encoding is None:
        encoding = element(0x6240, element(0x5034, compression))
    track += element(0x6d80, encoding)
    return h + element(0x18538067,info + element(0x1654ae6b,element(0xae,track)) +
                        cluster(element(0xa3,block(1,0,0x80,packet)),0))


def cases():
    pcm = bytes(range(128))*32
    for name,mode,encode in (("deflate",0,zlib.compress),("bzip2",1,bz2.compress)):
        wire = encode(pcm)
        yield name,document(mode,b"",wire),pcm
        yield name+"-junk",document(mode,b"",wire+b"trailing"),pcm
        yield name+"-short",document(mode,b"",wire[:-4]),None
        yield name+"-bad",document(mode,b"",b"bad stream"),None
        yield name+"-empty",document(mode,b"",b""),None
    literal = bytes(range(24))
    yield "lzo",document(2,b"",bytes([17+len(literal)])+literal+b"\x11\0\0"),literal
    yield "lzo-bad",document(2,b"",b"\0\0\0"),None
    yield "stripped",document(3,b"\xad\x14",pcm),b"\xad\x14"+pcm
    yield "empty-prefix",document(3,b"",pcm),pcm


def track_cases():
    from base64 import b64encode
    key = b"\0\xffsecret\0identifier"
    private, raw = b"Codec Header", b"\x11\x12"
    def entry(kind,scope,body):
        return element(0x6240,uint(0x5032,scope)+uint(0x5033,kind)+body)
    def encrypted(key):
        return element(0x5035,uint(0x47e1,5)+element(0x47e2,key))
    def compression(mode,prefix=b""):
        return element(0x5034,uint(0x4254,mode)+element(0x4255,prefix))
    for scope in (1,2,3):
        layout=entry(1,scope,encrypted(key))
        yield f"encrypted-{scope}",document(0,b"",raw,encoding=layout),raw,b64encode(key).decode()
    for mode,pack in ((0,zlib.compress),(1,bz2.compress)):
        for scope in (1,2,3):
            layout=entry(0,scope,compression(mode))
            data=pack(raw) if scope&1 else raw
            cp=pack(private) if scope&2 else private
            yield f"private-{mode}-{scope}",document(0,b"",data,encoding=layout,private=cp),raw,None
    yield "bad-private",document(0,b"",raw,encoding=entry(0,2,compression(0)),private=b"broken"),raw,None
    yield "unsupported",document(0,b"",raw,encoding=entry(0,1,compression(0x100000000))),raw,None
    yield "empty-key",document(0,b"",raw,encoding=entry(1,1,encrypted(b""))),raw,None
    repeated=entry(0,1,compression(3,b"x"))+entry(0,1,compression(3,b"y"))
    yield "combined",document(0,b"",raw,encoding=repeated),raw,None

def grade(stock, checked, work):
    work.mkdir(parents=True, exist_ok=True)
    rows = {}
    for name,wire,expected,key in [(n,w,e,None) for n,w,e in cases()] + list(track_cases()):
        path = work/(name+".mkv")
        path.write_bytes(wire)
        for transport,src,data in (("file",path,None),("pipe","pipe:0",wire)):
            args=["-loglevel","warning","-fflags","+nofillin+noparse","-f","matroska",
                  "-show_packets","-show_streams","-show_data","-of","json",src]
            reference,result=(observe(arm/"ffprobe",args,data) for arm in (stock,checked))
            assert reference==result,(name,transport,reference,result)
            status,output,diagnostic=result
            report=json.loads(output)
            packets=report.get("packets",[])
            if key is not None:
                assert report["streams"][0]["tags"]["enc_key_id"] == key, name
            if name == "bad-private":
                assert b"Failed to decode codec private data" in diagnostic
            if name == "combined":
                assert b"Multiple combined encodings not supported" in diagnostic
            if expected is not None:
                assert len(packets)==1 and dump_bytes(packets[0]["data"])==expected,(name,diagnostic)
            else:
                assert not packets,(name,diagnostic)
            rows[f"{name}-{transport}"]=[status,len(packets)]
    return {"comparisons":len(rows),"exit_codes_and_packets":rows}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("stock","checked","work","report"):
        p.add_argument("--"+name,type=Path,required=True)
    a=p.parse_args();r=grade(a.stock,a.checked,a.work)
    a.report.write_text(json.dumps(r,indent=2)+"\n")
    print(r["comparisons"],"paired public compressed packet reads")
