"""Build the original pristine and marked resident-swap callers."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0,str(ROOT))
from benchmarks.studies.stdlib.utf8_marked.prepare import issuer

HISTORICAL = "b8ebb2c5b99bb149cf502edda25b98f052e82e2a"
ORIGINAL_ISSUER = "cea48e724c203c2e491000de69fe9cd63ecdcc62"
BEFORE = "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
AFTER = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
SOURCE = {"vive":HISTORICAL, "before":BEFORE, "after":AFTER, "clang":HISTORICAL}
ISSUER = {"vive":ORIGINAL_ISSUER, "before":BEFORE, "after":AFTER}
ROLES = {"historical":("vive","clang"), "shipping":("before","after","clang")}
CACHE = Path(os.environ.get("VIVE_DEQUE_SWAP_MARKS_CACHE","/tmp/vive-deque-resident-swap-marks"))
MARKER = "xatu_deque_swap_region"
BENCH = Path("core/bench/deque-swap")
WORKER = Path("core/bench/slice-match/query-only/Worker.lean")
READER = Path("core/bench/owned-vector/scoped_ir.py")
PATHS = ["core/std", BENCH / "resident_cost.cpp", BENCH / "resident_cost.vive.in", WORKER]
FLAGS = ["-O3","-march=x86-64-v3"]


def command(*args, **kwargs):
    return subprocess.run([str(x) for x in args],check=True,**kwargs)


def stage(args,pin):
    dest = args.cache / "sources" / pin
    if not dest.is_dir():
        dest.parent.mkdir(parents=True,exist_ok=True)
        with tempfile.TemporaryDirectory(dir=dest.parent) as temporary:
            tree=Path(temporary)/"source"
            tree.mkdir()
            with tempfile.TemporaryFile() as arc:
                command("git","-C",args.repo,"archive",pin,"--",*PATHS,stdout=arc)
                arc.seek(0)
                command("tar","-xf","-","-C",tree,stdin=arc)
            tree.rename(dest)
    return dest


def actor(args,role,kind):
    return args.cache/"actors"/role/kind


def build(args,role,kind):
    dest=actor(args,role,kind)
    if all((dest/name).is_file() for name in ("pristine","outlined")):
        return dest
    dest.mkdir(parents=True,exist_ok=True)
    source=stage(args,SOURCE[role])
    symbol=("clang" if role=="clang" else "vive")+"_deque_swap_work"
    driver=dest/"driver.o"
    command(args.cc,*FLAGS,"-std=c11","-DKERNEL="+symbol,"-c",HERE/"cost-driver.c","-o",driver)
    if role=="clang":
        for name, marker in (("pristine",[]),("outlined",["-DMARKERS"])):
            obj=dest/(name+".o")
            owned=["-DOWNED"] if kind=="owner" else []
            command(args.cxx,*FLAGS,"-std=c++20","-stdlib=libstdc++",*owned,*marker,"-c",
                    source/BENCH/"resident_cost.cpp","-o",obj)
            command(args.cxx,driver,obj,"-o",dest/name)
    else:
        core=issuer(args,ISSUER[role])
        template=(source/BENCH/"resident_cost.vive.in").read_text()
        values={"T":kind,"MODULE":os.path.relpath(source/"core/std/owned_deque.vive",dest)}
        if kind=="word":
            values.update(MAKE="set item tag",READ="set tag item")
        else:
            values.update(MAKE="xor tail tag 90\n  owner.from item tag tail else failed",
                          READ="owner.load tag item 0 else lost")
        for key,value in values.items():
            template=template.replace("@"+key+"@",value)
        trace=dest/"cost.vive"
        trace.write_text(template)
        pristine=command(core/".lake/build/bin/nativeC","export",trace,"swap_cost",symbol,
                         stdout=subprocess.PIPE,text=True).stdout
        worker=command(args.lake,"env","lean","--run",source/WORKER,trace,"swap_cost","deque_swap",
                       cwd=core,stdout=subprocess.PIPE,text=True).stdout.strip()
        renamed,count=re.subn(r"\b"+re.escape(worker)+r"\(",MARKER+"(",pristine)
        outlined,definitions=re.subn(r"static inline (bool|int) "+MARKER+r"\(",
                                     r"__attribute__((noinline)) \1 "+MARKER+"(",renamed)
        if count!=3 or definitions!=2:
            raise ValueError(f"the checked swap must have one declaration, definition and source call: {role}/{kind}")
        (dest/"worker.txt").write_text(worker+"\n")
        for name,code in (("pristine",pristine),("outlined",outlined)):
            unit,obj=dest/(name+".c"),dest/(name+".o")
            unit.write_text(code)
            command(args.cc,*FLAGS,"-std=c11","-I",core/"runtime","-c",unit,"-o",obj)
            command(args.cc,driver,obj,"-o",dest/name)
    return dest


def options(parser):
    parser.add_argument("--cache",type=Path,default=CACHE)
    parser.add_argument("--repo",type=Path,default=ROOT)
    parser.add_argument("--lake",default=os.environ.get("LAKE","lake"))
    parser.add_argument("--cc",default=os.environ.get("CC","clang-18"))
    parser.add_argument("--cxx",default=os.environ.get("CXX","clang++-18"))
    parser.add_argument("--comparison",choices=ROLES,default="historical")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--sources-only",action="store_true")
    args=parser.parse_args()
    for role in ROLES[args.comparison]:
        stage(args,SOURCE[role])
        if not args.sources_only:
            for kind in ("word","owner"):
                build(args,role,kind)
