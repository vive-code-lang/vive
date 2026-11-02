"""One prepared membership or projected lower-bound call on the original word deque."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import struct
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
sys.path.insert(0,str(ROOT))
from benchmarks.studies.stdlib import source_marks as marks
from benchmarks.studies.stdlib.public_core import run, value_compiler

SHIPPING={"before":"b5df8260c36f9208b1617c1a51c9fc84aace0bed","after":"c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
DEFAULT="deque-final-projected-cost"
FIXTURE="core/bench/deque-search"
FIELDS=("n","pivot","needle","projected")
MAX=(1<<64)-1


def build(args,name,recipes,original_units):
    root=args.cache/"products"/name
    manifest=root/"build.json"
    if manifest.exists():return json.loads(manifest.read_text())
    root.mkdir(parents=True,exist_ok=True)
    spec=recipes[DEFAULT if name in SHIPPING else name]
    original=marks.source(args.repo,spec,root/"original",HERE/"source")
    entry = original / FIXTURE / "query_measure.vive"
    revision = SHIPPING.get(name, spec["compiler"])
    supplied = getattr(args, name + "_core") if name in SHIPPING else args.historical_core
    core = value_compiler(args.repo, revision, args.cache, args.lake, supplied, ("nativeC",))
    admission = None
    if name in SHIPPING:
        current = marks.source(args.repo, {"base": revision, "files": ["core/std"], "patch": None},
                               root / "current", HERE / "source")
        current_entry = current / FIXTURE / entry.name
        current_entry.parent.mkdir(parents=True, exist_ok=True)
        text = entry.read_text().replace("import storage\n", "")
        if name == "before":
            text = "import storage\n" + text
        entry.write_text(text)
        current_entry.write_text(text)
        if name == "after":
            for imported in (original / "core/std").rglob("*.vive"):
                imported.write_text(imported.read_text().replace("import storage\n", ""))
        attempt = subprocess.run([core / ".lake/build/bin/nativeC", "export", current_entry,
                                  "measured_query", "vive_query", "--trust-foreign-module", current_entry],
                                 capture_output=True, text=True)
        admission = dict(revision=revision, accepted=attempt.returncode == 0, diagnostic=attempt.stderr.strip())
    unit=root/"unit.c"
    unit.write_text(run([core/".lake/build/bin/nativeC","export",entry,"measured_query","vive_query","--trust-foreign-module",entry]))
    matched=unit.read_text()==original_units[DEFAULT if name in SHIPPING else name]
    if name not in SHIPPING and not matched:raise ValueError((name,"complete original C differs"))
    obj=root/"unit.o"
    run([args.cc,"-O3","-std=c11","-march=x86-64-v3","-I",core/"runtime","-c",unit,"-o",obj])
    cpp=original/FIXTURE/"query_measure.cc"
    exe=root/"measure"
    run([args.cxx,"-std=c++20","-O3","-march=x86-64-v3",cpp,obj,"-o",exe])
    refusal=root/"refusals"
    run([args.cc,"-std=c11","-O3",HERE/"refused.c",obj,"-o",refusal])
    rows=[list(map(int,line.split())) for line in run([refusal]).splitlines()]
    expected=[[0,MAX,MAX,MAX,MAX],[0,MAX,MAX,MAX,MAX],[0,MAX,0,MAX,MAX],[1,0,0,0,MAX]]
    if rows!=expected:raise ValueError((name,"pivot, capacity and output guard",rows))
    result=dict(exe=str(exe),original_C_equal=matched,issued_bytes=unit.stat().st_size,refusals=rows,
                held_library=spec["source"], current_library_admission=admission)
    if name=="after":
        marked=root/"meter.o"
        run([args.cxx,"-std=c++20","-O3","-march=x86-64-v3","-Dmain=original_query_main","-c",cpp,"-o",marked])
        rust=root/"rust"
        run([args.rustc,"--edition=2021","-O","-Ctarget-cpu=x86-64-v3","-Clinker="+args.cc,
             "-Clink-arg="+str(marked),"-Clink-arg="+str(obj),"-Clink-arg=-lstdc++",HERE/"baseline.rs","-o",rust])
        result["rust"]=str(rust)
    manifest.write_text(json.dumps(result,indent=2)+"\n")
    return result


def grade(row, data):
    n = row["n"]
    needle = row["needle"]
    if row["projected"]:
        position = min(n, 4 * needle)
        expected = 2 * position + int(position < n)
    else:
        expected = int(needle < n)
    output = struct.unpack(f"<{n + 3}Q", data)
    if row["code"] != expected or output[0] != expected or output[2:] != (*range(n), MAX):
        raise ValueError((n, row["pivot"], needle, "position, residents or guard"))
    return output[1]


def measure(args,history,recipes,units,raw):
    stages=["shipping"] if args.shipping else (args.stages or (list(history) if args.full else [DEFAULT]))
    subjects={};jobs=[]
    for stage in stages:
        rows=history[DEFAULT if args.shipping else stage]["rows"]
        indices=[args.case] if args.case is not None else (range(len(rows)) if args.full else
                [i for i,r in enumerate(rows) if r["n"]==257])
        allowed=("before","after","cpp","rust") if args.shipping else ("vive","cpp")
        for actor in args.roles or allowed:
            if actor not in allowed:raise ValueError((stage,actor))
            name=("after" if actor in ("cpp","rust") else actor) if args.shipping else stage
            if name not in subjects:subjects[name]=build(args,name,recipes,units)
            for index in indices:
                row=rows[index];fields=[str(row[k]) for k in FIELDS]
                argv=([subjects[name]["rust"],"rust",*fields] if actor=="rust" else
                      [subjects[name]["exe"],"cpp" if actor=="cpp" else "vive",*fields])
                calls=grade(row,marks.ordinary(argv))
                if not args.shipping and calls!=row[actor+"_projects"]:raise ValueError((stage,actor,index,"projections"))
                jobs.append((stage,actor,index,row,argv,calls))
    def measured(job):
        stage,actor,index,row,argv,calls=job
        data,count=marks.observe(argv,None,raw/stage,f"{index}-{actor}")
        if grade(row,data)!=calls:raise ValueError((stage,actor,index,"marked projection count"))
        original=None if args.shipping else row["Ir"][actor]
        return dict(stage=stage,actor=actor,index=index,**{k:row[k] for k in FIELDS},code=row["code"],projections=calls,
                    returned_words=row["n"]+3,Ir=count,original_Ir=original,original_match=count==original if original else None)
    names = [(argv, history[DEFAULT if args.shipping else stage]["program_name_bytes"]["vive"])
             for stage, actor, index, row, argv, calls in jobs]
    with marks.recorded_names(names), ThreadPoolExecutor(max_workers=args.jobs) as workers:
        observations = list(workers.map(measured, jobs))
    return dict(subjects=subjects,ordinary_frames=len(jobs),marked_children=len(observations),rows=observations)


def main():
    start=time.monotonic();history=marks.load(HERE/"history.json.gz");recipes=marks.load(HERE/"source/revisions.json.gz")
    p=argparse.ArgumentParser(description=__doc__);marks.arguments(p,HERE)
    p.add_argument("--historical-core",type=Path);p.add_argument("--stages",nargs="+",choices=history);p.add_argument("--roles",nargs="+")
    args=p.parse_args();args.cache=args.cache.resolve()
    report=dict(original_frames=sum(len(s["rows"]) for s in history.values()),original_marks=sum(len(r["Ir"]) for s in history.values() for r in s["rows"]),
                mode="shipping" if args.shipping else "historical")
    if args.regrade:
        report["recorded_rows"] = marks.retained_rows(history)
    if not args.regrade:
        if args.shipping:args.rustc=marks.rust_188(args.rustc)
        if args.cpu is not None:os.sched_setaffinity(0,{args.cpu})
        units=marks.load(HERE/"source/original-units.json.gz")
        with tempfile.TemporaryDirectory(prefix="vive-single-deque-query-") as temp:
            report.update(measure(args,history,recipes,units,args.raw or Path(temp)))
    report["wall_seconds"]=time.monotonic()-start;marks.output(report,args.out)


if __name__=="__main__":main()
