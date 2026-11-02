"""Count the original 1,024 prepared projected-owner searches under Callgrind."""
import argparse
from bisect import bisect_right
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import fcntl
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]/"core/footprints"))
from objects import COMPILER_PATHS, ROOT, git_files

SOURCE = HERE/"source"
PINS = {"c78":"5616ea4abc0517d36bb0bfddaf5d8c6fdef90e56", "producer":"e8f389793dd9ab4e5f96d4edd0947bd6ea0c27cf",
        "before":"b5df8260c36f9208b1617c1a51c9fc84aace0bed", "after":"c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
ROLES = ("c78","canonical","producer","validated","before","after","rust","cpp")
SHAPES = ("repeated-hit","insertion-miss","mixed")
SIZES = (0,17,257,4096)
CFLAGS = ("-O3","-march=x86-64-v3")


def compiler(args, role):
    issuer = {"canonical":"producer", "validated":"producer", "after-positive-remainder":"after", "after-no-empty-branch":"after"}.get(role,role)
    given = getattr(args, issuer+"_core")
    core = given.resolve() if given else args.cache/"issuers"/issuer/"core"
    native = core/".lake/build/bin/nativeC"
    if not native.exists():
        git_files(args.repo,PINS[issuer],COMPILER_PATHS,core.parent)
        # Parallel Lean 4.19 jobs can open the first nested .olean before Lake
        # creates its parent directory on a fresh historical SDK.
        parents={file.relative_to(core).parent for file in (core/"Vive").rglob("*.lean")}
        for layout in ("lib/lean","ir"):
            for parent in parents:
                (core/".lake/build"/layout/parent).mkdir(parents=True,exist_ok=True)
        prefix = subprocess.check_output(["lean","--print-prefix"],cwd=core,text=True).strip()
        env = {**os.environ,"LAKE_CC":args.cc,"LIBRARY_PATH":str(Path(prefix)/"lib")}
        subprocess.run([args.lake,"build","nativeC"],cwd=core,env=env,check=True)
    return native,core/"runtime"


def program(args,role,archive):
    out=args.cache/"programs"/role
    out.mkdir(parents=True,exist_ok=True)
    exe=out/"search"
    ready=out/"ready.json"
    if ready.exists():
        return exe,json.loads(ready.read_text())
    driver=out/"driver.o"
    subprocess.run([args.cc,"-std=c11",*CFLAGS,"-c",SOURCE/"key-prebuilt-driver.c","-o",driver],check=True)
    meta={"role":role}
    if role=="cpp":
        subprocess.run([args.cxx,"-std=c++20",*CFLAGS,driver,SOURCE/"stock.cpp","-o",exe],check=True)
    elif role=="rust":
        lib=out/"rust.a"
        subprocess.run([args.rustc,"--edition=2021","--crate-type=staticlib","-O","-Ctarget-cpu=x86-64-v3",
                        "-Cpanic=abort",SOURCE/"key-prebuilt-stock.rs","-o",lib],check=True)
        subprocess.run([args.cc,driver,lib,"-ldl","-lm","-lpthread","-o",exe],check=True)
    else:
        native,runtime=compiler(args,role)
        bench=out/"subject/bench/slice-search-by"
        std=out/"subject/std"
        bench.mkdir(parents=True,exist_ok=True)
        std.mkdir(parents=True,exist_ok=True)
        unit=out/"unit.c"
        entry=bench/"projected-query.vive"
        shutil.copyfile(SOURCE/entry.name,entry)
        module=SOURCE/("validated-slice-search-by.vive" if role=="validated" else "slice-search-by.vive")
        body=module.read_text()
        if role.startswith("after"):
            body=body.replace("import storage\n","",1)
        (std/"slice_search_by.vive").write_text(body)
        wrong=bench/"wrong-key-probe.vive"
        shutil.copyfile(SOURCE/wrong.name,wrong)
        if role=="before":
            entry=bench/"entry.vive"
            entry.write_text("import storage\nimport projected-query.vive\n")
            wrong=bench/"wrong-entry.vive"
            wrong.write_text("import storage\nimport wrong-key-probe.vive\n")
        denial=subprocess.run([native,"export",wrong,"bad","rejected"],capture_output=True)
        if not denial.returncode or b"different view" not in denial.stdout+denial.stderr:
            raise ValueError((role,"the wrong-parent probe was not refused by the checked export"))
        generated=subprocess.check_output([native,"export",entry,"search_workload","vive_projected_workload"])
        matched=role in archive["units"]
        if matched and generated!=archive["units"][role].encode():
            raise ValueError((role,"reissued C differs from the timed provider"))
        if role=="after-positive-remainder":
            # The probe has already refused zero. For every positive uint64_t n,
            # n - (n >> 1) is positive before the singleton case selects zero.
            statement=b"L5: s9 = s5 - s7; goto L6;"
            if generated.count(statement)!=1:
                raise ValueError("the c601 probe subtraction differs")
            generated=generated.replace(statement,b"L5: s9 = s5 - s7; __builtin_assume(s9 != 0); goto L6;")
        unit.write_bytes(generated)
        flags=["-std=c11",*CFLAGS,"-I",runtime,"-I",out,"-DQUERY=vv_p_1"]
        obj=out/"query.o"
        if role=="after-no-empty-branch":
            assembly=out/"query.s"
            subprocess.run([args.cc,*flags,"-S",SOURCE/"key-prebuilt-adapter.c","-o",assembly],check=True)
            text=assembly.read_text()
            start=text.index("run_query:")
            end=text.index(".Lfunc_end",start)
            # The singleton exits before the subtraction. The following zero
            # branch cannot fire for n > 1, because n - floor(n/2) is positive.
            pattern=r"(\tcmpq\t\$1, (%\w+)\n\tje\t(\.LBB\d+_\d+)\n(?:#[^\n]*\n)*\tsubq\t%\w+, \2\n)\tje\t\3\n"
            worker,changes=re.subn(pattern,r"\1",text[start:end])
            if changes!=1:
                raise ValueError("expected one zero branch after the positive search remainder in Clang 18 run_query")
            assembly.write_text(text[:start]+worker+text[end:])
            subprocess.run([args.cc,"-c",assembly,"-o",obj],check=True)
        else:
            subprocess.run([args.cc,*flags,"-c",SOURCE/"key-prebuilt-adapter.c","-o",obj],check=True)
        subprocess.run([args.cc,driver,obj,"-ldl","-lm","-lpthread","-o",exe],check=True)
        refused=out/"refused"
        subprocess.run([args.cc,*flags,SOURCE/"refused.c",obj,"-o",refused],check=True)
        actual_refusal=subprocess.run([refused,"linked"],capture_output=True)
        if actual_refusal.returncode!=42:
            raise ValueError((role,"linked query did not abort on the missing owner payload"))
        meta.update(issued_bytes=len(generated),original_unit_reproduced=matched,
                    refusal=subprocess.check_output([refused],text=True).strip(),worker="vv_p_1",
                    wrong_parent="scoped record belongs to a different view",linked_missing_payload_aborted=True)
    ready.write_text(json.dumps(meta)+"\n")
    return exe,meta


def expected(n,shape):
    keys=[2*(i//4) for i in range(n)]
    out=[]
    for i in range(1024):
        hit=2*((37*i+3)%max(1,(n+3)//4))
        needle=hit if shape==0 else hit+1 if shape==1 else ((1<<64)-1,hit,hit+1)[i%3]
        upper=bisect_right(keys,needle)
        found=upper>0 and keys[upper-1]==needle
        out.append([needle,2*(upper-found)+int(found)])
    return out


def run(args,folder):
    archive=json.loads(gzip.decompress((HERE/"original.json.gz").read_bytes()))
    roles=args.roles or (ROLES if args.profile=="original" else ("c78","before","after","rust","cpp"))
    cases=[(n,s) for n in SIZES for s in range(len(SHAPES))] if args.profile=="original" else [(257,2)]
    if args.size is not None or args.shape:
        cases=[(args.size if args.size is not None else 257,SHAPES.index(args.shape or "mixed"))]
    args.cache.mkdir(parents=True,exist_ok=True)
    with (args.cache/"prepare.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        programs={role:program(args,role,archive) for role in roles}
    gold={}
    for n,s in cases:
        key=f"{n}-{SHAPES[s]}"
        frames=expected(n,s)
        if frames!=archive["frames"][key]:
            raise ValueError((key,"independent oracle differs from original complete frame"))
        gold[n,s]="".join(f"{k} {v}\n" for k,v in frames).encode()
        for role,(exe,_) in programs.items():
            if subprocess.check_output([exe,str(n),str(s)])!=gold[n,s]:
                raise ValueError((role,key,"complete prepared output differs before profiling"))

    def marked(job):
        n,s,role=job
        name=f"{n}-{SHAPES[s]}-{role}"
        dump=folder/(name+".callgrind")
        p=subprocess.run(["valgrind","--tool=callgrind","--instr-atstart=no","--callgrind-out-file="+str(dump),
                          programs[role][0],str(n),str(s)],capture_output=True,check=True)
        (folder/(name+".stdout")).write_bytes(p.stdout)
        (folder/(name+".stderr")).write_bytes(p.stderr)
        if p.stdout!=gold[n,s]:
            raise ValueError((name,"complete output differs under Callgrind"))
        ir=int(re.search(r"^totals:\s*(\d+)",dump.read_text(),re.M)[1])
        reported=int(re.search(rb"Collected\s*:\s*([\d,]+)",p.stderr)[1].replace(b",",b""))
        if not ir or ir!=reported:
            raise ValueError((name,ir,reported))
        old=archive["cohorts"].get(role,archive["cohorts"]["c78"] if role=="rust" else {})
        return dict(role=role,residents=n,shape=SHAPES[s],queries=1024,ir=ir,
                    original_ir=old.get("regraded_ir",{}).get(f"{n}-{SHAPES[s]}/"+("rust" if role=="rust" else "vive")),
                    hits=sum(v%2 for _,v in archive["frames"][f"{n}-{SHAPES[s]}"]))

    jobs=[(n,s,role) for n,s in cases for role in roles]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        marks=list(pool.map(marked,jobs))
    return dict(profile=args.profile,roles=roles,checked_products={r:v[1] for r,v in programs.items()},
                checked_output_values=len(jobs)*1024,original_marks=sum(len(v["regraded_ir"]) for v in archive["cohorts"].values()),
                observations=marks)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--profile",choices=("bounded","original"),default="bounded")
    p.add_argument("--roles",nargs="+",choices=(*ROLES,"after-positive-remainder","after-no-empty-branch"))
    p.add_argument("--size",type=int,choices=SIZES)
    p.add_argument("--shape",choices=SHAPES)
    p.add_argument("--repo",type=Path,default=ROOT)
    p.add_argument("--cache",type=Path,default=ROOT/".research-cache/benchmarks/c78-projected-search")
    p.add_argument("--capture-dir",type=Path)
    p.add_argument("--jobs",type=int)
    p.add_argument("--cc",default="clang-18")
    p.add_argument("--cxx",default="clang++-18")
    p.add_argument("--rustc",default="rustc")
    p.add_argument("--lake",default="lake")
    for name in PINS:
        p.add_argument("--"+name+"-core",type=Path)
    p.add_argument("--out","--output",type=Path)
    args=p.parse_args()
    if sys.platform != "linux":
        p.error("the prepared guest-instruction counters require Linux and Callgrind")
    if args.jobs is None:
        args.jobs = min(4, len(os.sched_getaffinity(0)))
    if not subprocess.check_output([args.rustc,"--version"],text=True).startswith("rustc 1.88.0 "):
        args.rustc=subprocess.check_output(["rustup","which","--toolchain","1.88.0","rustc"],text=True).strip()
    start=time.monotonic()
    manager=nullcontext(args.capture_dir) if args.capture_dir else tempfile.TemporaryDirectory()
    with manager as directory:
        directory=Path(directory)
        directory.mkdir(parents=True,exist_ok=True)
        report=run(args,directory)
    report["study_seconds"]=time.monotonic()-start
    data=json.dumps(report,indent=2)+"\n"
    if args.out:
        args.out.parent.mkdir(parents=True,exist_ok=True)
        args.out.write_text(data)
    else:
        print(data,end="")
