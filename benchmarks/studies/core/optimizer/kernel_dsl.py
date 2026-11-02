#!/usr/bin/env python3
"""Time the historical kernelC DSL with its original Clang C++ and Rust loops."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0,str(ROOT))
from benchmarks.catalog import Case
from benchmarks.measure import host, invoke, sample


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core",type=Path,default=Path(os.getenv("VIVE_BENCH_CORE", ROOT / "core")))
    parser.add_argument("--out",type=Path)
    parser.add_argument("--check",action="store_true",help="compile and check every lane without timing")
    parser.add_argument("--epilogue", action="store_true", help="add the original LLVM minimum-VF=4 epilogue intervention")
    parser.add_argument("--cpu",type=int)
    parser.add_argument("--blocks",type=int,default=8)
    args=parser.parse_args()
    core=args.core.resolve()
    compiler=core/".lake/build/bin/kernelC"
    if not compiler.exists():
        raise SystemExit(f"Build kernelC in {core} or set VIVE_BENCH_CORE.")
    original=ROOT/"core/bench/kernels"
    cc=os.getenv("CC") or "clang"
    cxx=os.getenv("CXX") or "clang++"
    rustc=os.getenv("RUSTC") or "rustc"
    darwin=platform.system()=="Darwin"
    arch="-mcpu=native" if platform.machine().lower() in ("arm64","aarch64") else "-march=native"
    flags=["-O3",arch,"-fPIC"]
    with tempfile.TemporaryDirectory(prefix="vive-kernel-dsl-") as temp:
        work=args.out.resolve() if args.out else Path(temp)
        work.mkdir(parents=True,exist_ok=True)
        generated=work/"lanes.c"
        generated.write_bytes(subprocess.check_output([compiler],cwd=core))
        native=ROOT/"benchmarks/native"
        driver=work/"driver"
        subprocess.run([cxx,"-std=c++17",*flags,"-I",native,native/"driver.cpp",Path(__file__).with_name("lanes.cpp"),
                        *([] if darwin else ["-ldl"]),"-o",driver],check=True)
        libraries={}
        names = ["kernelC", "cpp", "rust"]
        if args.epilogue:
            names.append("epilogue")
        for name in names:
            obj=work/(name+".o")
            if name=="rust":
                cmd=[rustc,"--edition=2021","--crate-type=lib","--emit=obj","-Copt-level=3","-Ctarget-cpu=native",
                     "-Cpanic=abort",original/"kernels.rs","-o",obj]
            else:
                cmd=([cxx,"-std=c++20",*flags,"-c",original/"kernels.cpp"] if name=="cpp"
                     else [cc,"-std=c11",*flags,"-c",generated])+["-o",obj]
            if name == "epilogue":
                cmd += ["-mllvm", "-epilogue-vectorization-minimum-VF=4"]
            subprocess.run(cmd,check=True)
            lib=work/(name+(".dylib" if darwin else ".so"))
            subprocess.run([cc,"-dynamiclib" if darwin else "-shared",obj,"-o",lib],check=True)
            libraries[name]=lib
        results={"subject":"kernelC lane DSL","git_revision":subprocess.check_output(
            ["git","-C",core,"rev-parse","HEAD"],text=True).strip(),"host":host(args.cpu),
            "toolchains":{name:subprocess.check_output([tool,"--version"],text=True).splitlines()[0]
                          for name,tool in (("clang",cc),("clang++",cxx),("rustc",rustc))},"cases":{}}
        for op in ("affine","axpy"):
            product={"driver":str(driver),"arms":{("after" if k=="kernelC" else k):
                     {"library":str(v),"symbol":"vive_"+op} for k,v in libraries.items()}}
            for shape,n in (("tail",23),("row",256)):
                case=Case("dsl-"+op+"-"+shape,"lanes",op+"-"+shape,"u32 lane",n,2048)
                for arm in product["arms"]:invoke(product,arm,case,0,20261102)
                if args.check:
                    results["cases"][case.name]={"lanes_checked":n,"arms":names}
                else:
                    observation=sample(case,product,args.blocks,2,20261102)
                    for field in ("ns_per_call","ns_per_unit"):
                        observation[field]["kernelC"]=observation[field].pop("after")
                    for row in observation["samples"]:
                        row["order"]=["kernelC" if k=="after" else k for k in row["order"]]
                        row["ns"]["kernelC"]=row["ns"].pop("after")
                    observation["kernelC_over"]=observation.pop("after_over")
                    results["cases"][case.name]=observation
        text=json.dumps(results,indent=2)+"\n"
        if args.out:(work/"kernel-dsl.json").write_text(text)
        print(text,end="")

if __name__=="__main__":
    main()
