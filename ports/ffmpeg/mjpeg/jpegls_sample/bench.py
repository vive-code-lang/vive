"""Time two registered FFmpeg products and CharLS after checking complete RGB output."""
import argparse
import itertools
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.h264_annexb.bench import ticks
from upstream.avclient import client_link


def ffmpeg(build, film):
    return [build/"ffmpeg","-nostdin","-v","error","-threads","1","-flags","+bitexact",
            "-i",film,"-map","0:v:0","-threads","1","-pix_fmt","rgb24","-c:v","rawvideo","-f","rawvideo","pipe:1"]


def command_time(cmd):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    subprocess.run(cmd,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,check=True)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round(((after.ru_utime-before.ru_utime)+(after.ru_stime-before.ru_stime))*1e9)


def resident(cmd):
    out=subprocess.check_output(cmd,text=True)
    t,*witness=map(int,out.split())
    return t,witness


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("external","local","charls","work"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--files",type=Path,nargs="+",required=True)
    p.add_argument("--cpu",type=int,required=True)
    p.add_argument("--repeats",type=int,default=4)
    p.add_argument("--per-order",type=int,default=6)
    p.add_argument("--prepare-only",action="store_true")
    a=p.parse_args()
    os.sched_setaffinity(0,{a.cpu})
    siblings=Path(f"/sys/devices/system/cpu/cpu{a.cpu}/topology/thread_siblings_list").read_text().strip()
    sibling,=[n for n in range(os.cpu_count()) if n!=a.cpu and
              Path(f"/sys/devices/system/cpu/cpu{n}/topology/thread_siblings_list").read_text().strip()==siblings]
    a.work.mkdir(parents=True,exist_ok=True)
    products={k:getattr(a,k).resolve() for k in ("external","local")}
    for name,build in products.items():
        exe=a.work/name
        if a.prepare_only:
            flags=client_link(build)
            flags[1:1]=["-O3","-UNDEBUG","-I.","-Isrc",str(HERE.parent/"mjpeg_tables/bench.c")]
            flags[flags.index("ffprobe_g")]=str(exe)
            subprocess.run(flags,cwd=build,check=True)
    cells=[]
    for film in a.files:
        cli={"charls":[a.charls,film,"0"],**{name:ffmpeg(b,film) for name,b in products.items()}}
        clients={name:[a.charls if name=="charls" else a.work/name,film,str(a.repeats)] for name in cli}
        oracle=subprocess.check_output(cli["charls"])
        assert len(oracle) and all(subprocess.check_output(cli[n])==oracle for n in products),film
        expected=[1,a.repeats,a.repeats,len(oracle)*a.repeats]
        assert all(resident(cmd)[1]==expected for cmd in clients.values())
        if a.prepare_only:
            print(film.name,len(oracle),expected,flush=True)
            continue
        for mode in ("resident","command"):
            accepted,rows=[],[]
            for order in list(itertools.permutations(cli))*a.per_order:
                while True:
                    before=ticks(sibling)
                    trial={}
                    for n in order:
                        if mode=="resident":
                            t,witness=resident(clients[n])
                            assert witness==expected
                        else:
                            t=command_time(cli[n])
                        trial[n]=t
                    after=ticks(sibling)
                    total,idle=(v-u for u,v in zip(before,after))
                    row=dict(order=order,sibling_ticks=total,sibling_idle=idle,cpu_ns=trial)
                    rows.append(row)
                    if total>0 and idle>=0.9*total:
                        accepted.append(trial)
                        break
            scores={}
            for n in cli:
                ratios=[r[n]/r["charls"] for r in accepted]
                scores[n]=dict(cpu_ns=statistics.median(r[n] for r in accepted),paired_ratio=statistics.median(ratios),
                               quartiles=statistics.quantiles(ratios,n=4,method="inclusive"))
            cells.append(dict(file=film.name,scope=mode,repeats=a.repeats,cpu=a.cpu,sibling=sibling,
                              rgb_bytes=len(oracle),accepted=len(accepted),attempts=len(rows),scores=scores,rows=rows))
            (a.work/"timing.json").write_text(json.dumps(cells,indent=2)+"\n")
            print(film.name,mode,len(accepted),len(rows),scores,flush=True)
