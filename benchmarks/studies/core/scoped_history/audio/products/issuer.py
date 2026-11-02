#!/usr/bin/env python3
"""Count whole nativeC exports on the seven operands of the selected select/store study."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import tempfile

from scoped_audio import PINS, ROOT, application, unified_application, dump
from prepare import DEFAULT_COMPILERS, historical_compilers


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--issuer",action="append",default=[],metavar="NAME=NATIVEC",help="add a historical executable")
    p.add_argument("--before-core",type=Path,help="also measure this pre-unification Core directory")
    p.add_argument("--after-core",type=Path,help="also measure this unified Core directory")
    p.add_argument("--application",type=Path,help="reuse the 88de1b37b application source")
    p.add_argument("--original",action="store_true",help="run all seven original roots twice per issuer")
    p.add_argument("--compilers", type=Path, default=DEFAULT_COMPILERS)
    p.add_argument("--jobs",type=int,help="concurrent issuer processes, capped by the available CPUs; --original defaults to one")
    p.add_argument("--out",type=Path,default=Path(tempfile.gettempdir())/"vive-selected-issuer")
    args=p.parse_args()
    cpus=len(os.sched_getaffinity(0)) if hasattr(os,"sched_getaffinity") else os.cpu_count() or 1
    workers=min(args.jobs if args.jobs is not None else (1 if args.original else 4),cpus)
    work=args.out.resolve();work.mkdir(parents=True,exist_ok=True)
    app=application(work,args.application)
    roles={name:(Path(binary).resolve(),app)for name,binary in (s.split("=",1) for s in args.issuer)}
    cores={name:core.resolve()for name,core in (("before",args.before_core),("after",args.after_core))if core}
    if args.original and not roles:
        roles.update({name:(binary,app)for name,binary in historical_compilers(args.compilers, workers).items()})
    if not roles and not cores:
        cores["after"]=ROOT/"core"
    for name,core in cores.items():
        roles[name]=core/".lake/build/bin/nativeC",app if name=="before" else unified_application(app,work)
    operands=PINS["issuer_operands"] if args.original else PINS["issuer_operands"][:1]
    def collect(job):
        name,(binary,source),operand,repeat=job
        stem=name+"-"+operand["root"]+"-"+str(repeat)
        unit=work/(stem+".c");profile=work/(stem+".callgrind")
        argv=["valgrind","--tool=callgrind","--quiet","--callgrind-out-file="+str(profile),
              binary,"export",source/operand["file"],operand["root"],"vive_port_entry"]
        with unit.open("wb") as stdout:
            proc=subprocess.run(argv,stdout=stdout,stderr=subprocess.PIPE,env=os.environ|
                                {"VIVE_STDLIB":str(source/"core/std"),"LEAN_NUM_THREADS":"1"})
        if proc.returncode:
            raise RuntimeError(f"{stem}: {proc.stderr.decode()[-1800:]}")
        ir=int(re.search(r"^totals: (\d+)$",profile.read_text(),re.M)[1])
        return dict(issuer=name,source=operand["file"],root=operand["root"],repeat=repeat,
                    guest_instructions=ir,emitted_c_bytes=unit.stat().st_size)
    jobs=[(name,role,operand,n)for name,role in roles.items()for operand in operands for n in range(2 if args.original else 1)]
    with ThreadPoolExecutor(workers)as pool:
        rows=list(pool.map(collect,jobs))
    dump(work/"result.json",dict(application=PINS["application"],rows=rows))
    print(work/"result.json")


if __name__=="__main__":
    main()
