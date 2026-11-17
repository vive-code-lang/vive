"""Compare VVC reference selection, slice/entry ownership and complete CABAC entry state."""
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


def executable(build,tmp,name,fix):
    rel=Path("libavcodec/vvc/dec.c")
    src=(build/"src"/rel).read_text()
    if fix:
        tree=tmp/"native"
        f=tree/rel
        f.parent.mkdir(parents=True)
        f.write_text(src)
        subprocess.run(["git","apply",HERE/"native-poc-distance.patch"],cwd=tree,
                       env=os.environ|{"GIT_CEILING_DIRECTORIES":str(tmp)},check=True)
        src=f.read_text()
    anchor="#if CONFIG_LIBVIVE_VVC_SLICE_CONTEXT"
    if anchor not in src:anchor="static int min_positive("
    hooks="""void *probe_realloc(void *,size_t,size_t);
void *probe_mallocz(size_t);
void *probe_calloc(size_t,size_t);
#define av_realloc_array probe_realloc
#define av_mallocz probe_mallocz
#define av_calloc probe_calloc
"""
    src=src.replace(anchor,hooks+anchor,1)
    anchor="static VVCFrameContext* get_frame_context("
    src=src.replace(anchor,"#undef av_realloc_array\n#undef av_mallocz\n#undef av_calloc\n"+anchor,1)
    f=tmp/(name+".c")
    f.write_text(src+f'\n#include "{HERE / "probe.c"}"\n')
    obj=registered_object(build,rel,f,tmp/(name+".o"))
    cmd=[w for w in link_line(build) if not w.endswith(".o")]
    out=tmp/name
    cmd[1:1]=[obj]
    cmd[cmd.index("-o")+1]=out
    subprocess.run(cmd,cwd=build,check=True)
    return out


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path);p.add_argument("candidate",type=Path);p.add_argument("--report",type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vvc-slice-context-") as d:
        tmp=Path(d);old,new=a.stock.resolve(),a.candidate.resolve()
        controls=[executable(old,tmp,"pinned",False),executable(old,tmp,"fixed",True),executable(new,tmp,"checked",False)]
        histories=[subprocess.check_output([exe]) for exe in controls]
        if len(set(histories))!=1: raise AssertionError("VVC CABAC entries, slice references or resource histories differ")
        beyond=[subprocess.check_output([exe,"extreme"]).splitlines() for exe in controls]
        if beyond[1]!=beyond[2] or beyond[0]==beyond[1]:
            raise AssertionError("signed full-range POC differences must agree with the widened native control")
    data=histories[0]
    result={"entry_states":data.count(b"entries "),"ordinary_reference_pairs":data.count(b"refs "),
            "allocation_histories":data.count(b"retry "),"observation_bytes":len(data),
            "full_range_reference_pairs":len(beyond[1]),
            "signed_overflow_corrections":sum(x!=y for x,y in zip(beyond[0],beyond[1],strict=True))}
    text=json.dumps(result,indent=2)+"\n"
    if a.report:a.report.write_text(text)
    print(text,end="")


if __name__=="__main__":
    main()
