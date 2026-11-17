"""Compare VVC per-picture table dimensions, buffers, reuse and partial allocation with FFmpeg."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
PORT=HERE.parents[1]
sys.path[:0]=[str(PORT),str(PORT/"upstream")]
from qoi_upstream_check import link_line
from upstream.registered_client import registered_object

SERVICES={"av_malloc":"probe_malloc","av_mallocz":"probe_mallocz","av_freep":"probe_freep",
          "av_refstruct_pool_alloc":"probe_pool","ff_vvc_ctu_free_cus":"probe_free_cus"}


def client(build,tmp,label,fixed):
    rel=Path("libavcodec/vvc/dec.c")
    s=(build/"src"/rel).read_text()
    if fixed:
        tree=tmp/"native"
        f=tree/rel;f.parent.mkdir(parents=True);f.write_text(s)
        subprocess.run(["git","apply",HERE/"native-table-ownership.patch"],cwd=tree,
                       env=os.environ|{"GIT_CEILING_DIRECTORIES":str(tmp)},check=True)
        s=f.read_text()
    a="#if CONFIG_LIBVIVE_VVC_PICTURE_TABLES"
    if a not in s:a="#define TAB_MAX 32"
    h="".join(f"extern __typeof__({f}) {n};\n#define {f} {n}\n" for f,n in SERVICES.items())
    u="".join(f"#undef {f}\n" for f in SERVICES)
    s=s.replace(a,h+a,1)
    src=tmp/(label+".c")
    src.write_text(s+"\n"+u+f'#include "{HERE / "probe.c"}"\n')
    obj=registered_object(build,rel,src,tmp/(label+".o"))
    cmd=[w for w in link_line(build) if not w.endswith(".o")]
    exe=tmp/label;cmd[1:1]=[obj];cmd[cmd.index("-o")+1]=exe
    subprocess.run(cmd,cwd=build,check=True)
    return exe


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path);p.add_argument("checked",type=Path);p.add_argument("--report",type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vvc-picture-tables-") as d:
        tmp=Path(d)
        controls=[client(a.stock.resolve(),tmp,"pinned",False),client(a.stock.resolve(),tmp,"fixed",True),
                  client(a.checked.resolve(),tmp,"surface",False)]
        full=[subprocess.check_output([x]) for x in controls]
        if full[1]!=full[2]:raise AssertionError("table allocation sizes, initialization, reset, or teardown differ")
        repairs=[subprocess.check_output([x,"repairs"],text=True) for x in controls]
        if repairs[1]!=repairs[2] or repairs[0]==repairs[1]:raise AssertionError(repairs)
        if not all(x in repairs[2] for x in ("reuse 0 alloc0 frees0","mono sao0/0 alf0/0",
                                              "orphan 0","failure -12 uninitialized-owners0",
                                              "shrink -12 uninitialized-owners0 out-of-storage0")):
            raise AssertionError(repairs)
    result={"picture_shapes":full[2].count(b"prepare "),"observation_bytes":len(full[2]),
            "pinned":repairs[0].splitlines(),"corrected":repairs[2].splitlines()}
    out=json.dumps(result,indent=2)+"\n"
    if a.report:a.report.write_text(out)
    print(out,end="")


if __name__=="__main__":
    main()
