#!/usr/bin/env python3
"""Replay the selected FFV1 gray and v3 application clocks with their original packet oracles."""
import argparse
from collections import defaultdict
import gzip
import importlib.util
import json
import os
from pathlib import Path
import random
import re
import runpy
import shutil
import statistics
import struct
import sys
import tarfile
import tempfile
import time

from prepare import DEFAULT_COMPILERS, compiler_root, historical_compilers
from scoped_audio import HERE, ROOT, application, dump, export, run, unified_application
sys.path.insert(0,str(ROOT))
from benchmarks.measure import median_interval

GRAY = ("gray65x37-g3","gray128x64-g3","gray257x19-g3")
V3 = ("rice","range","custom10")


def frames(work, count):
    full=work/"full";full.mkdir(exist_ok=True)
    with tarfile.open(HERE/"fixtures/gray-frames.tar.gz")as archive:
        archive.extractall(full,filter="data")
    if count==7:return full
    prefix=work/"prefix";prefix.mkdir(exist_ok=True)
    for p in full.glob("*.frame"):
        data=p.read_bytes();n,w,h,g=struct.unpack_from("<4Q",data)
        position=32
        for _ in range(count*2):
            length,=struct.unpack_from("<Q",data,position);position+=8+length
        (prefix/p.name).write_bytes(struct.pack("<4Q",count,w,h,g)+data[32:position])
    return prefix


def plan(app):
    ffv=app/"ports/ffmpeg/ffv1/v3"
    module=runpy.run_path(str(ffv/"build.py"))
    entries=[(Path("ports/ffmpeg/ffv1/v3")/(group+".vive"),name)for group,names in module["EXPORTS"].items()for name in names]
    return entries+[(Path("ports/ffmpeg/avi/index.vive"),name)for name in module["AVI_EXPORTS"]]


def products(app, cores, compilers, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    ordered = plan(app)
    issuers = {
        "predecessor": (compilers["affine"], app, compilers["affine"].parent / "runtime"),
        "selected": (compilers["select-store"], app, compilers["select-store"].parent / "runtime"),
    }
    for role, core in cores.items():
        source = app if role == "before" else unified_application(app, out)
        issuers[role] = core / ".lake/build/bin/nativeC", source, core / "runtime"
    members = {}
    for role, (binary, source, runtime) in issuers.items():
        stage = out / "generated" / role
        (stage / "v3").mkdir(parents=True, exist_ok=True)
        for name in ("ffv1_gray_encode", "ffv1_gray_decode"):
            text = export(binary, source / "ports/ffmpeg/ffv1/rows/gray.vive", name, "vive_" + name, source / "core/std")
            (stage / (name + ".c")).write_text(text)
        for path, name in ordered:
            text = export(binary, source / path, name, "vive_" + name, source / "core/std")
            (stage / "v3" / (name + ".c")).write_text(text)
        members[role] = stage, runtime
    for role,(units,runtime) in members.items():
        dest=out/role;dest.mkdir(exist_ok=True)
        for opt in ("O2","O3"):
            run([cc,"-"+opt,"-std=c11","-fPIC","-shared","-I",runtime,units/"ffv1_gray_encode.c",units/"ffv1_gray_decode.c",
                 "-o",dest/("gray-"+opt+".so")])
        ffmpeg=app/"ports/ffmpeg";objects=[]
        for _,name in ordered:
            obj=dest/(name+".o")
            run([cc,"-O2","-std=c11","-fPIC","-I",runtime,"-c",units/"v3"/(name+".c"),"-o",obj]);objects.append(obj)
        run([cc,"-O2","-std=c11","-fPIC","-shared",*objects,ffmpeg/"ffv1/v3/avi.c",ffmpeg/"avi/reader.c",
             ffmpeg/"avi/writer.c","-o",dest/"ffv1v3.so"])
    (out/"null").mkdir(exist_ok=True)
    for name in ("gray-O2.so","gray-O3.so","ffv1v3.so"):
        shutil.copyfile(out/"selected"/name,out/"null"/name)
    run(["clang","-O2",HERE/"sources/gray-timer.c","-ldl","-o",out/"gray-timer"])
    dump(out/"build.json",{"roles":["predecessor","selected","null",*cores],"application":str(app),
                           "cc":run([cc,"--version"]).splitlines()[0],"compiler_cores":{n:str(p)for n,p in cores.items()}})


def v3_child(argv):
    library,app,fixture,name,action,limit,iterations=argv
    source=json.loads(gzip.decompress(Path(fixture).read_bytes()))[name]
    codec_path=Path(app)/"ports/ffmpeg/ffv1/v3/codec.py"
    spec=importlib.util.spec_from_file_location("stored_ffv1_codec",codec_path)
    codec=importlib.util.module_from_spec(spec);spec.loader.exec_module(codec)
    import base64
    decode=base64.b64decode
    raw=[decode(x)for x in source["frames"][:int(limit)]];packets=[decode(x)for x in source["packets"][:int(limit)]]
    extra=decode(source["extra"]);native=codec.Native(Path(library));original=native.calls["ffv3_plane"];plane=[]
    def counted(*args):
        start=time.process_time_ns();result=original(*args);plane.append(time.process_time_ns()-start);return result
    native.calls["ffv3_plane"]=counted
    def one():
        decoder=codec.Codec(native,source["w"],source["h"],extra)
        stream=decoder if action=="decode" else codec.Codec(native,source["w"],source["h"],depth=source["depth"],shifts=(1,1),
              alpha=False,coder=source["mode"],grid=(decoder.columns,decoder.rows),ec=1,intra=0)
        got=[stream.decode(packet)[0] if action=="decode" else stream.encode(frame,i%source["gop"]==0,source["context"])
             for i,(frame,packet) in enumerate(zip(raw,packets))]
        if got != (raw if action=="decode" else packets):raise ValueError(f"{name} {action} differs from FFmpeg")
    one();plane.clear();cpu=time.process_time_ns();wall=time.perf_counter_ns()
    for _ in range(int(iterations)):one()
    print(json.dumps(dict(pid=os.getpid(),cpu=time.process_time_ns()-cpu,wall=time.perf_counter_ns()-wall,
                          plane_cpu=sum(plane),plane_calls=len(plane),frames=len(raw)*int(iterations))))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("gray","v3"))
    p.add_argument("--compilers", type=Path, default=DEFAULT_COMPILERS)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--application",type=Path);p.add_argument("--before-core", type=Path, default=os.getenv("VIVE_CORE_BEFORE"));p.add_argument("--after-core", type=Path, default=ROOT / "core")
    p.add_argument("--built",type=Path);p.add_argument("--cc",default="gcc-13")
    p.add_argument("--original",action="store_true",help="every original treatment, with seven gray frames or six v3 frames")
    p.add_argument("--blocks",type=int,default=6);p.add_argument("--seed",type=int,default=20261102)
    p.add_argument("--events",choices=("time","instructions"),default="time")
    p.add_argument("--out",type=Path,default=Path(tempfile.gettempdir())/"vive-select-store-codecs")
    args=p.parse_args();work=args.out.resolve();work.mkdir(parents=True,exist_ok=True);built=args.built or work/"build"
    if args.built is None:
        if compiler_root(args.compilers) != args.compilers:
            built = built / "source-reissues" / "affine-audio"
        app=application(work,args.application);cores={name:path.resolve()for name,path in (("before",args.before_core),("after",args.after_core or ROOT/"core"))if path}
        products(app, cores, historical_compilers(args.compilers, args.jobs), built, args.cc)
    metadata=json.loads((built/"build.json").read_text());roles=metadata["roles"];app=metadata["application"];n=(7 if args.mode=="gray" else 6) if args.original else (3 if args.mode=="gray" else 2)
    if args.mode=="gray":
        corpus=frames(work,n);cases=[(name,action,opt)for name in (GRAY if args.original else GRAY[:1])for action in ("encode","decode")for opt in (("O2","O3")if args.original else ("O3",))]
    else:cases=[(name,action,"O2")for name in (V3 if args.original else V3[:1])for action in ("encode","decode")]
    def command(case,role,iterations):
        name,action,opt=case
        if args.mode=="gray":return [built/"gray-timer",action,corpus/(name+"-"+action+".frame"),built/role/("gray-"+opt+".so"),iterations]
        return [sys.executable,Path(__file__).resolve(),"child-v3",built/role/"ffv1v3.so",app,HERE/"fixtures/ffv1-v3.json.gz",name,action,n,iterations]
    rec={"mode":args.mode,"seed":args.seed,"roles":roles,"frames_per_sequence":n,"blocks":args.blocks}
    if args.events=="instructions":
        if args.mode!="gray":p.error("the original v3 observer measures plane clocks and calls")
        counts=[]
        for case in cases:
            for role in roles:
                if role=="null":continue
                key="-".join(case);path=work/(key+"-"+role+".callgrind")
                r=json.loads(run(["valgrind","--tool=callgrind","--quiet","--instr-atstart=no","--callgrind-out-file="+str(path),*command(case,role,3)]))
                counts.append({"case":key,"role":role,"guest_instructions":int(re.search(r"^totals: (\d+)$",path.read_text(),re.M)[1]),"result":r})
        rec["counts"]=counts
    else:
        rng=random.Random(args.seed);schedule=[(case,block)for case in cases for block in range(args.blocks)];rng.shuffle(schedule)
        samples=defaultdict(list);iterations=3 if args.mode=="v3" and args.original else 1
        for case,block in schedule:
            arms=list(roles);rng.shuffle(arms);r={role:json.loads(run(command(case,role,iterations)))for role in arms}
            samples["/".join(case)].append({"block":block,"order":arms,"arms":r})
        result={}
        for key,rows in samples.items():
            events=("cpu","wall","plane_cpu")if args.mode=="v3"else ("cpu","wall")
            comparisons={}
            for new,old in (("selected","predecessor"),("null","selected"),("after","before")):
                if new not in roles or old not in roles:continue
                for event in events:
                    v=[r["arms"][new][event]/r["arms"][old][event]for r in rows]
                    comparisons[new+"/"+old+"/"+event]={"median":statistics.median(v),"interval95":median_interval(v)}
            result[key]={"median_cpu_ns_per_sequence":{role:statistics.median(r["arms"][role]["cpu"]/iterations for r in rows)for role in roles},"paired":comparisons}
        rec.update(samples=samples,summary=result,iterations=iterations)
    dump(work/"result.json",rec);print(work/"result.json")


if __name__=="__main__":
    if len(sys.argv)>1 and sys.argv[1]=="child-v3":v3_child(sys.argv[2:])
    else:main()
