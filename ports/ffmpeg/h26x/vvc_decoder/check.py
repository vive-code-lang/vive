"""Compare the VVC decoder's registered callbacks, ring state and actual decoded frames."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from qoi_upstream_check import link_line
from upstream.registered_client import registered_object

SERVICES = ("av_cpu_count", "ff_cbs_init", "ff_cbs_read_extradata_from_codec", "av_calloc",
            "frame_context_init", "ff_vvc_executor_alloc", "ff_vvc_frame_wait", "frame_end",
            "ff_vvc_output_frame", "decode_nal_units", "ff_vvc_frame_submit", "ff_vvc_report_frame_finished",
            "ff_vvc_unref_frame", "ff_vvc_sei_reset", "ff_vvc_flush_dpb", "ff_cbs_fragment_free",
            "ff_vvc_executor_free", "frame_context_free", "av_free", "ff_h274_hash_freep",
            "ff_vvc_ps_uninit", "ff_cbs_close")


def executable(build, tmp, name, correction=False):
    rel = Path("libavcodec/vvc/dec.c")
    source = (build / "src" / rel).read_text()
    if correction:
        tree = tmp/"corrected-source"
        f = tree/rel
        f.parent.mkdir(parents=True)
        f.write_text(source)
        f.with_name("dec.h").write_bytes((build / "src" / rel.with_name("dec.h")).read_bytes())
        subprocess.run(["git", "apply", HERE / "native-queue.patch"], cwd=tree,
                       env=os.environ|{"GIT_CEILING_DIRECTORIES":str(tmp)}, check=True)
        source = f.read_text()
    # Original parsing and picture finalization have been compiled above this
    # point. Redirect precisely the native services used by the queue.
    mark = "#if !CONFIG_LIBVIVE_VVC_DECODER"
    if mark not in source:
        mark = "static int wait_delayed_frame("
    hooks = "".join(f"extern __typeof__({n}) probe_{n};\n#define {n} probe_{n}\n" for n in SERVICES)
    hooks += "int probe_hardware(AVCodecContext *);\n#undef FF_HW_SIMPLE_CALL\n#define FF_HW_SIMPLE_CALL(ctx, name) probe_hardware(ctx)\n"
    source = source.replace(mark, hooks+"\n"+mark, 1)
    cleanup = "".join(f"#undef {n}\n" for n in SERVICES)
    entry=f if correction else tmp/(name+".c")
    entry.write_text(source+"\n"+cleanup+f'#include "{HERE / "probe.c"}"\n')
    obj=registered_object(build, rel, entry, tmp/(name+".o"))
    cmd=[word for word in link_line(build) if not word.endswith(".o")]
    program=tmp/name
    cmd[1:1]=[obj]
    cmd[cmd.index("-o")+1]=program
    subprocess.run(cmd,cwd=build,check=True)
    return program


def controls(stock, checked, temp):
    orig=executable(stock,temp,"original")
    fixed=executable(stock,temp,"corrected",True)
    surface=executable(checked,temp,"surface")
    histories=[subprocess.check_output([prog]) for prog in (orig,fixed,surface)]
    if len(set(histories))!=1:
        raise AssertionError("VVC initialization, cleanup or ordinary packet/drain histories differ")
    repairs=[subprocess.check_output([prog,"repairs"],text=True) for prog in (orig,fixed,surface)]
    if repairs[0]==repairs[1] or repairs[1]!=repairs[2]:
        raise AssertionError(f"VVC callback repair differs\noriginal: {repairs[0]}\nfixed: {repairs[1]}\nsurface: {repairs[2]}")
    long = re.findall(r"long (\d+) expected(\d+) wait(-?\d+).*? => (-?\d+) outside(\d+)",repairs[2])
    if len(long)!=4 or any(int(i)!=int(j) or (int(result),int(outside))!=(-706,0) for _,i,j,result,outside in long):
        raise AssertionError(repairs[2])
    if not all(s in repairs[2] for s in (" => -711 0/0"," => -710 0/0")) or repairs[0].count(" => 229 0/0")!=2:
        raise AssertionError("decoder did not preserve backend submit errors")
    observed=histories[0]
    return {"open_close":observed.count(b"open "),"packets":observed.count(b"packet "),
            "flushes":observed.count(b"flush "),"observation_bytes":len(observed),
            "original_long_and_submit":repairs[0].splitlines(),
            "corrected_long_and_submit":repairs[2].splitlines()}


def decode(build, sample, threads, low_delay):
    command=[build/"ffmpeg","-v","error","-threads",str(threads)]
    if low_delay: command+=["-flags","+low_delay"]
    command+=["-f","vvc","-i",sample,"-bitexact","-c:v","rawvideo","-f","framecrc","pipe:1"]
    return subprocess.check_output(command)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("candidate",type=Path)
    p.add_argument("--vvc",type=Path,action="append",default=[])
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    old,new=a.stock.resolve(),a.candidate.resolve()
    with tempfile.TemporaryDirectory(prefix="vive-vvc-queue-") as tmp:
        result=controls(old,new,Path(tmp))
    result["decoded"]={}
    for sample in a.vvc:
        rows={}
        for threads,low in ((1,False),(3,False),(3,True)):
            native=decode(old,sample,threads,low)
            if native!=decode(new,sample,threads,low):
                raise AssertionError(f"{sample.name}: frames differ with {threads} threads and low_delay={low}")
            rows[f"threads={threads},low_delay={low}"]=sum(row.startswith(b"0,") for row in native.splitlines())
        result["decoded"][sample.name]=rows
    out=json.dumps(result,indent=2)+"\n"
    if a.report:a.report.write_text(out)
    print(out,end="")


if __name__=="__main__":
    main()
