#!/usr/bin/env python3
"""Change only the UTF-8 scalar encoder and reserve helper in the original UTF-16 receiver."""
import argparse
import copy
import json
from pathlib import Path
import re
from runpy import run_path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
KERNEL = "std_text_utf16_conversion"
SYMBOL = "vive_bench_" + KERNEL
CURRENT = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
ENCODER = ("utf8_scalar","utf8_scalar_encode")
RESERVE = ("byte_vector","reserve_bytes")
VARIANTS = {"historical":(),"current-encoder":(ENCODER,),"current-reserve":(RESERVE,),"current-both":(ENCODER,RESERVE)}
SHAPES = ["std-text-utf16-conversion-"+action+"-"+shape+"-65536" for action in ("strict","lossy","encode")
          for shape in ("ascii","bmp","surrogates","unpaired-tail")]


def emit(output, compiler):
    output.mkdir(parents=True,exist_ok=True)
    builder = run_path(str(ROOT/"benchmarks/cases/stdlib/text"/KERNEL/"source.py"))["write_source"]
    clock = ROOT/"benchmarks/cases/stdlib/text/shared/clock.vive"
    with tempfile.TemporaryDirectory(prefix="vive-utf16-support-") as tmp:
        for name, changes in VARIANTS.items():
            work = Path(tmp).resolve()/name
            work.mkdir()
            program = builder(ROOT,work)
            for module, procedure in changes:
                selected = work/(module+".vive")
                current = subprocess.check_output(["git","show",CURRENT+":core/std/"+module+".vive"],
                                                  cwd=ROOT,text=True)
                definition = re.compile(r"(?m)^(?:private )?proc "+procedure+r"\b[^\n]*\n(?s:.*?)^end$")
                body = definition.search(current)[0]
                selected.write_text(definition.sub(lambda _:body,selected.read_text(),count=1))
            product = subprocess.check_output([compiler,"export",program,"utf16_work",SYMBOL,
                                               "--trust-foreign-module",clock])
            (output/(name+".c")).write_bytes(product)


def profile(sources, built, output, cc):
    build = json.loads((built/"build.json").read_text())
    stock = build["products"][KERNEL]
    original = Path(stock["arms"]["after"]["object"]).parent
    runtime = Path(build["prepared"])/"runtime/after"
    with tempfile.TemporaryDirectory(prefix="vive-utf16-counts-") as tmp:
        work=Path(tmp)
        modified=copy.deepcopy(build)
        product=modified["products"][KERNEL]
        product["arms"]={}
        for name in VARIANTS:
            obj,library=work/(name+".o"),work/(name+".so")
            subprocess.run([cc,"-O3","-march=x86-64-v3","-fPIC","-std=c11","-I",runtime,"-c",
                            sources/(name+".c"),"-o",obj],check=True)
            subprocess.run([cc,"-shared","-pthread",obj,original/"after-meter.o",
                            original.parent/"runtime-after.o","-o",library],check=True)
            product["arms"][name]={"object":str(obj),"library":str(library),"symbol":SYMBOL}
        (work/"build.json").write_text(json.dumps(modified))
        subprocess.run([sys.executable,HERE/"run.py","--built",work,"--instruction-build",work,
                        "--metric","instructions","--out",output,*SHAPES],check=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    commands=parser.add_subparsers(dest="action",required=True)
    source=commands.add_parser("emit",help="emit four portable C products on the compiler host")
    source.add_argument("--compiler",type=Path,default=ROOT/"core/.lake/build/bin/nativeC")
    source.add_argument("--out",type=Path,required=True)
    counter=commands.add_parser("profile",help="count the four variants on x86 Linux")
    counter.add_argument("--sources",type=Path,required=True)
    counter.add_argument("--built",type=Path,required=True,help="stock x86-64-v3 build from the text counter study")
    counter.add_argument("--out",type=Path,required=True)
    counter.add_argument("--cc",default="clang")
    args=parser.parse_args()
    if args.action=="emit":emit(args.out,args.compiler)
    else:profile(args.sources,args.built,args.out,args.cc)


if __name__=="__main__":
    main()
