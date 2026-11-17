"""Compare registered Matroska document admission, attachments, chapters and timing."""
import argparse
import base64
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from matroska.check import block,cluster,element,uint
from matroska.lacing.check import observe

PNG=base64.b64decode("iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNk+A8AAwUBASBHt2YAAAAASUVORK5CYII=")


def attached(name,kind,data):
    row=uint(0x46ae,13)
    if name is not None:row+=element(0x466e,name)
    if kind is not None:row+=element(0x4660,kind)
    if data is not None:row+=element(0x465c,data)
    return element(0x61a7,row+element(0x467e,b"Picture or data"))


def movie(doctype=b"matroska",fields=b"",scale=1000000,duration=None,chapters=(),attachments=(),date=None):
    doc=element(0x4282,doctype) if doctype is not None else b""
    head=element(0x1a45dfa3,doc+fields)
    info=uint(0x2ad7b1,scale)+element(0x7ba9,b"Header")+element(0x4d80,b"Vive")
    if duration is not None:info+=element(0x4489,duration)
    if date is not None:info+=element(0x4461,date)
    track=uint(0xd7,3)+uint(0x73c5,9)+uint(0x83,2)+element(0x86,b"A_PCM/INT/LIT")
    track+=element(0xe1,element(0xb5,struct.pack(">d",8000))+uint(0x6264,16))
    metadata=element(0x1549a966,info)+element(0x1654ae6b,element(0xae,track))
    if attachments:metadata+=element(0x1941a469,b"".join(attachments))
    if chapters:
        rows=[element(0xb6,uint(0x73c4,uid)+uint(0x91,start)+uint(0x92,finish)) for uid,start,finish in chapters]
        metadata+=element(0x1043a770,element(0x45b9,b"".join(rows)))
    return head+element(0x18538067,metadata+cluster(element(0xa3,block(3,0,0x80,b"\x11\x12")),0))


def cases():
    yield "matroska",movie(),None
    yield "webm",movie(b"webm"),None
    yield "unknown",movie(b"other"),b"Unknown EBML doctype"
    yield "omitted-doctype",movie(None),None
    for name,id,value in (("read-version",0x42f7,2),("max-length",0x42f3,9),("max-id",0x42f2,5),("doc-version",0x4285,4)):
        yield name,movie(fields=uint(id,value)),None
    yield "version-warning",movie(fields=uint(0x4285,3)),b"using unsupported features"
    yield "scale-zero",movie(scale=0,duration=struct.pack(">d",125.5)),None
    for k,v in (("half",24.5),("negative",-1.5),("nan",float("nan")),("infinite",float("inf")),("long",float(1<<63))):
        yield "duration-"+k,movie(scale=1001,duration=struct.pack(">d",v)),None
    yield "creation",movie(date=(-130000001).to_bytes(8,"big",signed=True)),None
    yield "chapters",movie(chapters=[(4,0,5),(5,0,7),(6,90,100),(7,80,110),(8,95,120),(0,100,120)]),None
    yield "mixed-attachments",movie(attachments=[attached(b"p.png",b"image/png;encoded",PNG),
        attached(b"f.ttf",b"application/x-truetype-font",b"font"),attached(b"r.bin",b"binary",b"\0\xff"),
        attached(b"unknown",b"application/unregistered",b"q"),attached(None,b"x",b"invalid")]),b"incomplete attachment"
    yield "short-header",movie()[:6],b"EBML header parsing failed"


def grade(stock,checked,work):
    work.mkdir(parents=True,exist_ok=True)
    rows={}
    for name,wire,warn in cases():
        path=work/(name+".mkv");path.write_bytes(wire)
        for transport,src,data in (("file",path,None),("pipe","pipe:0",wire)):
            for explode in (False,True) if name in ("unknown","omitted-doctype","short-header") else (False,):
                opts=["-err_detect","explode"] if explode else []
                args=["-loglevel","warning",*opts,"-f","matroska","-show_format","-show_packets",
                      "-show_chapters","-show_streams","-show_data","-of","json",src]
                stock_read,actual=(observe(arm/"ffprobe",args,data) for arm in (stock,checked))
                assert stock_read==actual,(name,transport,explode,stock_read,actual)
                rc,stdout,log=stock_read
                if warn:assert warn in log,(name,log)
                if name=="unknown":assert (rc!=0)==explode
                if name in ("matroska","webm","chapters","mixed-attachments"):assert rc==0
                output=json.loads(stdout)
                if name=="chapters":assert [c["id"] for c in output["chapters"]]==[4,5,6,8]
                rows[f"{name}-{transport}-{int(explode)}"]=(rc,len(output.get("streams",[])),len(output.get("chapters",[])))
    return {"comparisons":len(rows),"status_streams_chapters":rows}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for key in ("stock","checked","work","report"):cli.add_argument("--"+key,type=Path,required=True)
    a=cli.parse_args();r=grade(a.stock,a.checked,a.work)
    a.report.write_text(json.dumps(r,indent=2)+"\n");print(r["comparisons"],"paired registered header reads")
