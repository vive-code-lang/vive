"""Compare normal checked child reversal with Rust slices and C++ ranges."""
import argparse
import json
import os
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
core = here.parents[2]
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("issuer", type=Path)
args.add_argument("out", type=Path)
args.add_argument("--match-owner-layout", action="store_true")
options = args.parse_args()
issuer, out = options.issuer, options.out
out.mkdir()
bins = issuer / ".lake/build/bin"
cc = os.environ["CC"]
cxx = os.environ.get("CXX", "clang++-18")
rust = os.environ["RUSTC"]
flags = ["-O3", "-march=x86-64-v3"]
layouts = ("clock-first", "clock-padded")
geometries = {"empty": (0,0,1), "short": (16,16,0), "left": (4096,2048,0),
              "both": (16384,8192,1), "whole": (65536,65536,0)}
kinds = [(1, "descriptor")] if options.match_owner_layout else [(0,"word"), (1,"box")]
cases = {f"{kind}-{label}": (*args, boxed)
         for boxed,kind in kinds for label,args in geometries.items()}

def run(argv):
    p = subprocess.run(argv,text=True,capture_output=True)
    if p.returncode:
        raise RuntimeError((list(map(str,argv)),p.returncode,p.stderr[-1600:]))
    return p.stdout

def write(name,data):
    (out/(name+".json")).write_text(json.dumps(data,indent=2)+"\n")

def expected(n,cut,both,_boxed):
    items=list(range(1,n+1))
    items[:cut]=reversed(items[:cut])
    if both:
        items[cut:]=reversed(items[cut:])
    h=7
    for item in reversed(items):
        h=(h*33+item) % (1<<64)
    return h

driver=out/"driver.o"
run([cc,*flags,"-std=c11","-c",here/"reverse_cost.c","-o",driver])
(out/"padding.S").write_text(".text\n.balign 64\n.fill 521,1,0x90\n.section .note.GNU-stack,\"\",@progbits\n")
run([cc,"-c",out/"padding.S","-o",out/"padding.o"])
source=here/"reverse_cost.vive"
front=run([bins/"vive","check",source]).strip()
roles={k:[] for k in ("vive","rust","cpp")}
for role in roles:
    (out/role).mkdir()
for kind in ("words","boxes"):
    unit=out/"vive"/(kind+".c")
    entry = "reverse_sized_boxes" if options.match_owner_layout and kind == "boxes" else "reverse_" + kind
    unit.write_text(run([bins/"nativeC","export",source,entry,
                         "vive_reverse_"+kind,"--trust-foreign-module",source]))
    obj=unit.with_suffix(".o")
    run([cc,*flags,"-std=c11","-I",core/"runtime","-c",unit,"-o",obj])
    roles["vive"].append(obj)
lib=out/"rust/body.a"
rust_layout = ["--cfg", "matched_owner"] if options.match_owner_layout else []
run([rust,*rust_layout,"--edition=2021","--crate-type=staticlib","-Copt-level=3","-Cpanic=abort",
     "-Ctarget-cpu=x86-64-v3",here/"reverse_cost.rs","-o",lib])
roles["rust"].append(lib)
obj=out/"cpp/body.o"
cpp_layout = ["-DMATCHED_OWNER"] if options.match_owner_layout else []
run([cxx,*cpp_layout,*flags,"-std=c++20","-c",here/"reverse_cost.cpp","-o",obj])
roles["cpp"].append(obj)
subjects,bindings,controls={},{},{}
for role,objects in roles.items():
    addresses=set()
    for layout in layouts:
        exe=out/role/layout
        cmd=[cxx,*flags,*([out/"padding.o"] if layout=="clock-padded" else []),
             driver,*objects,"-ldl","-lm","-pthread","-o",exe]
        run(cmd)
        slot=role+"/"+layout
        subjects[slot]=str(exe)
        sym=next(line for line in run(["nm","-n",exe]).splitlines() if line.endswith(" T vive_reverse_words"))
        addresses.add(sym)
        bindings[slot]=dict(link=list(map(str,cmd)),entry=sym)
        for label,args in cases.items():
            digest,ns=map(int,run([exe,*map(str,args),"1"]).split())
            assert digest==expected(*args) and ns>0,(slot,label,digest)
            controls[slot+"/"+label]=[digest,ns]
    assert len(addresses)==2
write("clock-config",dict(candidate="vive",baselines=["rust","cpp"],layouts=layouts,
    labels=list(cases),case_sizes=[args[0] for args in cases.values()],case_args=list(cases.values()),
    seed=42086,min_pilot_service_ns=30000000,stage="child-reverse-clock",samples="child-reverse-samples",
    region="Split one initialized vector and reverse one or both exclusive child slices. Fill and full owner/destination readback are outside the interval."))
for name,data in (("subjects",subjects),("bindings",bindings),("controls",controls),
                  ("digests",{str(i):expected(*args) for i,args in enumerate(cases.values())})):
    write(name,data)
write("profile",dict(source=run(["git","-C",core,"rev-parse","HEAD"]).strip(),
                     issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
                     rust=run([rust,"--version"]).strip(),cpp=run([cxx,"--version"]).splitlines()[0],frontend=front,
                     owner_control="pointer and variable length (1 through 4)" if options.match_owner_layout else "single pointer"))
print(len(controls),"complete child reversal products")
