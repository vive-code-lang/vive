"""Compare AAC edit windows, priming and backward seeks with pinned FFmpeg."""
import argparse
import json
from pathlib import Path
import struct

from check import check_file, invoke, lines, oracle, stock_records
from fixtures import box, rewrite, source_pcm

TRAK = [b"moov",b"trak"]


def edited(source, output, start, length, lead=0):
    def make_edit(body):
        count = 2 if lead else 1
        assert len(body) == 20 and int.from_bytes(body[4:8], "big") == 1
        rows = struct.pack(">I i I", lead, -1, 65536) if lead else b""
        rows += struct.pack(">I i I", length, start, 65536)
        return box(b"elst", struct.pack(">II", 0, count) + rows)
    body = source.read_bytes()
    new, n = rewrite(body, [*TRAK,b"edts",b"elst"], make_edit)
    assert n == 1
    growth = len(new) - len(body)
    if growth:
        def relocate(stco):
            count = int.from_bytes(stco[4:8], "big")
            offsets = struct.unpack_from(f">{count}I",stco,8)
            return box(b"stco",stco[:8]+struct.pack(f">{count}I",*(pos+growth for pos in offsets)))
        new, n = rewrite(new,[*TRAK,b"mdia",b"minf",b"stbl",b"stco"],relocate)
        assert n == 1
    output.write_bytes(new)
    return output


def check(stock, app, cli, mutant, work):
    work.mkdir(parents=True,exist_ok=True)
    src = work/"complete.m4a"
    invoke([stock/"ffmpeg","-v","error","-y","-f","s16le","-ar","44100","-ac","2","-i","pipe:0",
            "-c:a","aac","-b:a","96k","-threads:a","1","-movflags","faststart",src],source_pcm(145000))
    spans = [
        ("two-packet-priming",2048,1200,0),
        ("partial-first",1536,1200,0),
        ("trim-86ms",1536,86,0),
        ("long-preroll",70003,84,0),
        ("empty-leading",70003,84,250),
        ("zero-between-samples",70003,0,0),
        ("zero-on-sample",73728,0,0),
        ("zero-at-origin",0,0,0),
    ]
    seek = oracle(stock,work)
    result = {"packet_observations":0,"packet_bytes_compared":0,"public_index_seeks":0,
              "stock_stream_copies":0,"fixtures":[]}
    for name,start,ms,lead in spans:
        f=edited(src,work/(name+".m4a"), start, ms, lead)
        check_file(stock,app,cli,seek,f,result)
        _,pkts,_,_ = stock_records(stock/"ffprobe",f)
        result["fixtures"][-1].update({"media_start_ticks":start,"edit_ms":ms,"empty_ms":lead,
            "first_pts":int(pkts[0][2]),"last_pts":int(pkts[-1][2]),"skip_samples":int(pkts[0][8]),
            "discarded_packets":sum(p[7][1]=="D" for p in pkts)})
    if mutant:
        f=work/"trim-86ms.m4a"
        correct=lines(invoke([app,"--probe",f]).stdout)
        changed=lines(invoke([mutant,"--probe",f]).stdout)
        assert len(changed)>len(correct) and changed[:len(correct)]==correct
        result["source_mutant"]={"stock_packets":len(correct)-1,"mutant_packets":len(changed)-1}
    return result


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,required=True)
    p.add_argument("--app",type=Path,required=True)
    p.add_argument("--cli",type=Path)
    p.add_argument("--mutant",type=Path)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--report",type=Path,required=True)
    a=p.parse_args()
    r=check(a.stock.resolve(),a.app.resolve(),(a.cli or a.app).resolve(),a.mutant and a.mutant.resolve(),a.work.resolve())
    a.report.write_text(json.dumps(r,indent=2)+"\n")
    print(r["packet_observations"],"AAC packet observations,",r["public_index_seeks"],"public seeks")
