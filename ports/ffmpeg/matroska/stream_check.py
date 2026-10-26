"""Compare the bounded Matroska reader with stock and hold actual CLI input open."""
import argparse
import json
import os
from pathlib import Path
import select
import subprocess
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from matroska.check import ABSENT, NO_TIME, block, cluster, document, element, tracks, vint
from matroska.command_check import args
from pipe_test import drain_while_feeding, pipe_output
from remux.check import good, probe, same

UNKNOWN=(1<<64)-1


def rows(app, path, *, stream, all_tracks):
    flags=(["--stream"] if stream else [])+(["--all"] if all_tracks else [])
    out=good([app,*flags,"-" if stream else path],data=path.read_bytes() if stream else None).stdout
    lines=[line.split() for line in out.splitlines()]
    return {key:[list(map(int,ln[1:])) for ln in lines if ln[0]==key.encode()]
            for key in ("header","selected","track","packet","delay","skip","trim","preroll","coded")}


def compare(ffmpeg, probe_app, client, path):
    payload=path.read_bytes()
    data=probe(ffmpeg.with_name("ffprobe"),path,nofill=True)
    original=rows(probe_app,path,stream=False,all_tracks=True)
    for all_tracks in (True,False):
        mapped=original if all_tracks else rows(probe_app,path,stream=False,all_tracks=False)
        streamed=rows(probe_app,path,stream=True,all_tracks=all_tracks)
        if streamed["header"][0][0]==UNKNOWN:
            streamed["header"][0][0]=len(payload)
        same("all physical fields from the two checked readers",streamed,mapped)
    same("packet count",len(original["packet"]),len(data["packets"]))
    raw=json.loads(good([ffmpeg.with_name("ffprobe"),"-v","error","-fflags","+noparse+nofillin",
                         "-show_entries","packet=stream_index,pts,duration,flags,pos","-of","json",path]).stdout)["packets"]
    for pkt,physical,record in zip(data["packets"],raw,original["packet"]):
        number=original["track"][physical["stream_index"]][1]
        same("physical track, position, timestamp, duration and key",
             (record[3],record[6],record[4],record[10],record[5]),
             (number,int(physical["pos"]),physical.get("pts",NO_TIME) & ABSENT,physical.get("duration",0),int("K" in physical["flags"])))
        same("borrowed packet bytes",payload[record[7]:record[7]+record[8]],pkt["data"])
    for slot,sel in enumerate(original["selected"][0]):
        if not sel: continue
        field="v" if slot==0 else "a"
        argv=["-v","error","-f","matroska","-i","-","-map","0:"+field+":0","-c:"+field,"copy","-f","data","-"]
        same("real data mux from a pipe",pipe_output([client,*argv],payload),pipe_output([ffmpeg,*argv],payload))
    return {"bytes":len(payload),"packets":len(original["packet"]),"payload_bytes":sum(p[8] for p in original["packet"])}


def copy_args(app,source,dest,mode):
    if mode in ("data-a","data-v"):
        kind=mode[-1]
        return [app,"-v","error","-f","matroska","-i",source,"-map","0:"+kind+":0","-c:"+kind,"copy","-f","data",dest]
    return args(app,source,dest,mode)


def held(client,probe_app,ffmpeg,path,mode):
    data=path.read_bytes()
    r=rows(probe_app,path,stream=False,all_tracks=False)
    number=r["selected"][0][mode in ("pcm","data-a")]
    first=next(p for p in r["packet"] if p[3]==number)
    end=first[0]
    reference=good(copy_args(ffmpeg,path,"-",mode)).stdout
    with subprocess.Popen(copy_args(client,"pipe:0","pipe:1",mode),stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE,bufsize=0) as child:
        child.stdin.write(data[:end-1])
        assert not select.select([child.stdout],[],[],0.075)[0] and child.poll() is None
        begin=time.monotonic_ns()
        child.stdin.write(data[end-1:end])
        assert select.select([child.stdout],[],[],5)[0]
        prefix=os.read(child.stdout.fileno(),65536)
        latency_us=(time.monotonic_ns()-begin)//1000
        assert prefix and child.poll() is None
        same("physical selected bytes before producer EOF",prefix,reference[:len(prefix)])
        rest,err=drain_while_feeding(child,data[end:])
        assert child.returncode==0 and not err,(child.returncode,err)
        same("full output after producer completion",prefix+rest,reference)
    return {"input_prefix_bytes":end,"output_read_before_eof":len(prefix),"output_bytes":len(reference),
            "first_read_latency_us":latency_us}


def fragmented(client,fixture,reference):
    data=fixture.read_bytes()
    with subprocess.Popen(args(client,"-","-","pcm"),stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE,bufsize=0) as child:
        for b in data:
            child.stdin.write(bytes((b,)))
            time.sleep(.0005)
        out,err=child.communicate(timeout=10)
        assert child.returncode==0 and not err
        same("one-byte producer writes",out,reference)
    return len(data)


def refusals(client,work,good_data):
    # Finite first Cluster closes, then the next block claims bytes not present.
    first=cluster(element(0xa3,block(257,0,128,b"abcd")),time=0)
    bad=cluster(b"\xa3\x89xx",time=1)
    late=document(tracks(include_video=False),first+bad)
    named=work/"preserved.raw"
    sentinel=b"existing output\0\xff"
    named.write_bytes(sentinel)
    for dest in (named,"-"):
        r=subprocess.run(args(client,"-",dest,"pcm"),capture_output=True,input=late,timeout=10)
        same("late refusal",r.returncode,1)
        same("only complete predecessor was published",r.stdout,b"abcd" if dest=="-" else b"")
        assert b"Matroska " in r.stderr and b"Sanitizer" not in r.stderr and b"runtime error:" not in r.stderr
        same("existing named destination",named.read_bytes(),sentinel)
    none=work/"never-created.raw"
    variants={
        "invalid_marker": (b"\x00",b"element header"),
        "incomplete_id": (b"\x1a\x45",b"element header"),
        "incomplete_size": (bytes.fromhex("1a45dfa340"),b"element header"),
        "truncated_parent": (good_data[:-1],b"Matroska "),
        "metadata_limit": (bytes.fromhex("1a45dfa3")+vint(16*1024*1024+1),b"metadata limit"),
        "block_limit": (document(tracks(include_video=False),cluster(b"\xa3"+vint(64*1024*1024+1),time=0,unknown=True)),b"block limit"),
    }
    for key,(bad,diag) in variants.items():
        r=subprocess.run(args(client,"-",none,"pcm"),capture_output=True,input=bad,timeout=10)
        assert r.returncode==1 and not r.stdout and diag in r.stderr and not none.exists(),(key,r)
        assert b"Sanitizer" not in r.stderr and b"runtime error:" not in r.stderr
    # A skipped optional body can exceed the metadata budget without buffering it.
    padded=document(tracks(include_video=False),first+element(0xec,bytes(17*1024*1024))+first)
    result=pipe_output(args(client,"-","-","pcm"),padded)
    same("bounded drain of optional post-Cluster Void",result,b"abcdabcd")
    return [*variants,"late stdout retains complete predecessor","late named output preserves sentinel","17 MiB optional body drains past metadata budget"]


def prior_refusals(probe_app, directory, report):
    cases=json.loads(report.read_text())["refusals"]
    stages={}
    for name in cases:
        source=directory/(name+".mkv")
        result=subprocess.run([probe_app,"--stream","-"],input=source.read_bytes(),capture_output=True,timeout=10)
        assert result.returncode==1 and not result.stdout and b" refused with all " in result.stderr, (name,result)
        assert b"Sanitizer" not in result.stderr and b"runtime error:" not in result.stderr, (name,result)
        stages[name]=result.stderr.decode().split(" refused",1)[0]
    return stages


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for opt in ("probe","client","stock-build","work","report"):
        ap.add_argument("--"+opt,required=True,type=Path)
    ap.add_argument("--refusal-fixtures",type=Path,help="Directory materialized by matroska/check.py")
    ap.add_argument("--refusal-report",type=Path,help="Corresponding Matroska reference report")
    ap.add_argument("sources",nargs="+",type=Path)
    a=ap.parse_args()
    work=a.work; work.mkdir(parents=True,exist_ok=True)
    stock=a.stock_build/"ffmpeg"
    first=element(0xa3,block(257,0,128,b"01234567"))
    second=element(0xa3,block(257,1,128,b"abcdefgh"))
    handmade={}
    for seg,cl in ((False,False),(True,True),(False,True)):
        p=work/f"segment-{int(seg)}-cluster-{int(cl)}.mkv"
        p.write_bytes(document(tracks(include_video=False),cluster(first+second,time=0,unknown=cl),unknown=seg))
        handmade[p.stem]=p
    files=[*a.sources,*handmade.values()]
    results={p.name:compare(stock,a.probe,a.client,p) for p in files}
    rep=handmade["segment-0-cluster-0"]
    held_rows={p.name:held(a.client,a.probe,stock,p,"pcm") for p in handmade.values()}
    first_real=next((p for p in a.sources if p.name=="video_first_eof-input.mkv"),None)
    if first_real:
        held_rows["real_pcm"]=held(a.client,a.probe,stock,first_real,"pcm")
        held_rows["real_m4v_dump_extra"]=held(a.client,a.probe,stock,first_real,"dump_extra")
    compressed=next((p for p in a.sources if p.name=="avc-baseline-flac.mkv"),None)
    if compressed:
        held_rows["real_avc"]=held(a.client,a.probe,stock,compressed,"data-v")
        held_rows["real_flac"]=held(a.client,a.probe,stock,compressed,"data-a")
    out={"cases":results,"held_producer":held_rows,"single_byte_writes":fragmented(a.client,rep,b"01234567abcdefgh"),
         "refusals":refusals(a.client,work,rep.read_bytes())}
    if a.refusal_fixtures or a.refusal_report:
        if not (a.refusal_fixtures and a.refusal_report): ap.error("provide both refusal inputs")
        out["reference_refusals"]=prior_refusals(a.probe,a.refusal_fixtures,a.refusal_report)
    a.report.write_text(json.dumps(out,indent=2)+"\n")
    print(f"{len(results)} mapped/streamed files and {len(held_rows)} held-producer observations passed")


if __name__=="__main__":
    main()
