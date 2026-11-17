"""Compare codec packets reconstructed from Matroska blocks and WebVTT fields."""
import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.blocks.media import dump_bytes
from matroska.check import block, cluster, element, uint
from matroska.delivery.media import realaudio_288
from matroska.lacing.check import observe
from realmedia.sipr.check import document as sipr_document


def document(codec, typ, packets, private=b""):
    head = element(0x1a45dfa3, element(0x4282, b"matroska"))
    info = element(0x1549a966, uint(0x2ad7b1, 1000000))
    track = uint(0xd7, 1) + uint(0x73c5, 17) + uint(0x83, typ) + element(0x86, codec)
    if private:
        track += element(0x63a2, private)
    if typ == 1:
        track += element(0xe0, uint(0xb0, 32) + uint(0xba, 16))
    if typ == 2:
        track += element(0xe1, element(0xb5, struct.pack(">d", 8000)) + uint(0x9f,1))
    tracks = element(0x1654ae6b, element(0xae, track))
    data = b"".join(element(0xa3,block(1, i*20, 0x80, contents)) for i, contents in enumerate(packets))
    return head + element(0x18538067, info + tracks + cluster(data, 0))


def inputs():
    for damaged in (False, True):
        wire, frames = realaudio_288(damaged)
        yield "ra288-" + ("short" if damaged else "complete"), wire, [] if damaged else frames
    for flavor, size in enumerate((29,19,37,20)):
        wire, _ = sipr_document(flavor, size*2, 8)
        yield f"sipr-{flavor}", wire, None
    private = bytearray(78)
    struct.pack_into(">I", private, 24, 3)
    struct.pack_into(">HHH", private, 40, 4, 12, 3)
    rows = [bytes(range(i*12, (i+1)*12)) for i in range(4)]
    for codec in (b"A_REAL/COOK",b"A_REAL/ATRC"):
        wire = document(codec, 2, rows, private)
        expected = [rows[(0,2,1,3)[j%4]][(j//4)*3:(j//4+1)*3] for j in range(16)]
        yield codec.decode().split("/")[-1].lower(), wire, expected
    for name, packet, expected in (("bare",b"\n\nfirst\r\nlast\n",[b"first\r\nlast"]),
                                  ("settings",b"id\r\nline:42%\r\ncaption\r\n",[b"caption"]),
                                  ("empty",b"\n\n", [b""]),
                                  ("invalid",b"id\rX\nnot text",[])):
        yield "webvtt-"+name, document(b"D_WEBVTT/SUBTITLES",17,[packet]),expected
    for name, body in (("raw",b"\x11\x22\x33\x44"),
                       ("framed",b"\x00\x00\x00\x0aicpf\x11\x22")):
        expected = body if name=="framed" else (len(body)+8).to_bytes(4,"big")+b"icpf"+body
        yield "prores-"+name, document(b"V_PRORES",1,[body]),[expected]
    for name, blocks in (("one",[(0x1800,0x3412,b"raw")]),
                         ("several",[(0x800,0x1234,b"ab"),(0x1000,0x5678,b"cde")])):
        raw = struct.pack("<I",97)
        expected=b""
        for flags,crc,payload in blocks:
            raw += struct.pack("<II",flags,crc)
            if flags&0x1800!=0x1800:
                raw += struct.pack("<I",len(payload))
            raw += payload
            expected += struct.pack("<4sIHHIIIII",b"wvpk",len(payload)+24,0x410,0,0,0,97,flags,crc)+payload
        yield "wavpack-"+name,document(b"A_WAVPACK4",2,[raw],b"\x10\x04"),[expected]
    yield "wavpack-short",document(b"A_WAVPACK4",2,[b"short"],b"\x10\x04"),[]


def grade(stock, checked, work):
    work.mkdir(parents=True,exist_ok=True)
    results={}
    for name,wire,known in inputs():
        path=work/(name+".mkv")
        path.write_bytes(wire)
        for label,src,data in (("file",path,None),("pipe","pipe:0",wire)):
            cmd=["-fflags","+nofillin+noparse","-f","matroska","-show_packets","-show_data","-of","json",src]
            reference,output=(observe(r/"ffprobe",cmd,data) for r in (stock,checked))
            assert reference==output,(name,label,reference,output)
            rc,stdout,log=output
            packets=json.loads(stdout).get("packets",[])
            if known is not None:
                assert [dump_bytes(p["data"]) for p in packets]==known,(name,label,packets,log)
            else:
                assert len(packets)==16
            if name=="webvtt-settings":
                assert {side["side_data_type"] for side in packets[0]["side_data_list"]}=={"WebVTT ID","WebVTT Settings"}
            results[f"{name}-{label}"]=[rc,len(packets)]
    return {"comparisons":len(results),"exit_code_and_packets":results}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("stock","checked","work","report"):
        p.add_argument("--"+k,type=Path,required=True)
    a=p.parse_args()
    report=grade(a.stock,a.checked,a.work)
    a.report.write_text(json.dumps(report,indent=2)+"\n")
    print(report["comparisons"],"file and pipe codec packet comparisons")
