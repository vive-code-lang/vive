"""Read all four RealMedia SIPR packet sizes through Matroska files and pipes."""
import argparse
import json
import struct
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.check import block, cluster, element, uint
from matroska.lacing.check import observe


def document(flavor, width, blocks, damaged=False):
    private = bytearray(78)
    struct.pack_into(">H", private, 22, flavor)
    struct.pack_into(">I", private, 24, width)
    struct.pack_into(">HHH", private, 40, blocks, width, width)
    h = element(0x1a45dfa3, element(0x4282,b"matroska"))
    meta = element(0x1549a966, uint(0x2ad7b1,1000000))
    rate = element(0xb5,struct.pack(">f",8000))
    track = uint(0xd7,1) + uint(0x73c5,93) + uint(0x83,2) + element(0x86,b"A_REAL/SIPR")
    layout = element(0x1654ae6b,element(0xae,track+element(0x63a2,private)+element(0xe1,rate)))
    payload = bytes((i*73 + i//7*13) & 255 for i in range(blocks*width))
    frames = [payload[i:i+width] for i in range(0,len(payload),width)]
    if damaged:
        frames[-1] = frames[-1][:-1]
    data = b"".join(element(0xa3,block(1,i*20,0x80,v)) for i,v in enumerate(frames))
    return h + element(0x18538067,meta+layout+cluster(data,0)), payload


def grade(stock, checked, work):
    work.mkdir(parents=True,exist_ok=True)
    rows = {}
    for flavor, unit in enumerate((29,19,37,20)):
        for damaged in (False, True):
            wire, original = document(flavor, unit*2, 8, damaged)
            path = work / f"sipr-{flavor}-{'short' if damaged else 'full'}.mkv"
            path.write_bytes(wire)
            for source,data,transport in ((path,None,"file"),("pipe:0",wire,"pipe")):
                cmd=["-fflags","+nofillin+noparse","-f","matroska","-show_packets","-show_data","-of","json",source]
                ref,actual=(observe(r/"ffprobe",cmd,data) for r in (stock,checked))
                assert ref==actual,(path,transport)
                rc,stdout,log=actual
                packets=json.loads(stdout).get("packets",[])
                assert rc==0
                if damaged:
                    assert not packets and b"Corrupt sipr" in log
                else:
                    assert [p["size"] for p in packets]==[str(unit)]*16
                    output=b"".join(bytes.fromhex("".join(line.split(": ",1)[1][:39] for line in p["data"].splitlines() if line)) for p in packets)
                    assert len(output)==len(original) and output!=original
                rows[f"{path.stem}-{transport}"]=len(packets)
    return {"comparisons":len(rows),"packet_counts":rows}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("stock","checked","work","report"):
        p.add_argument("--"+k,type=Path,required=True)
    a=p.parse_args()
    results=grade(a.stock,a.checked,a.work)
    a.report.write_text(json.dumps(results,indent=2)+"\n")
    print(results["comparisons"],"matched public SIPR reads")
