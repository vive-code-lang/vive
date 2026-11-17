"""Compare the VVC decoder's coded-fragment state with FFmpeg and its corrected missing-slice control."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT),str(PORT/"upstream")]
from qoi_upstream_check import link_line
from upstream.registered_client import registered_object

SERVICES = ("ff_cbs_fragment_reset","ff_cbs_read_packet","ff_vvc_decode_aps","ff_vvc_sei_decode",
            "ff_vvc_report_frame_finished","slices_realloc","ff_vvc_decode_frame_ps","frame_context_setup",
            "ff_get_format","ff_vvc_decode_sh","frame_start","ff_vvc_slice_rpl","smvd_ref_idx","slice_init_entry_points")


def executable(build, tmp, label, fix):
    rel = Path("libavcodec/vvc/dec.c")
    source=(build/"src"/rel).read_text()
    if fix:
        tree=tmp/"src-fixed"
        f=tree/rel
        f.parent.mkdir(parents=True)
        f.write_text(source)
        subprocess.run(["git","apply",HERE/"native-missing-slice.patch"], cwd=tree,
                       env=os.environ|{"GIT_CEILING_DIRECTORIES":str(tmp)}, check=True)
        source=f.read_text()
    anchor="#if CONFIG_LIBVIVE_VVC_ACCESS_UNITS"
    if anchor not in source:anchor="static int slice_start("
    hooks="".join(f"extern __typeof__({n}) probe_{n};\n#define {n} probe_{n}\n" for n in SERVICES)
    hooks+="""int probe_hw_start(AVCodecContext *, AVBufferRef *, const uint8_t *, uint32_t);
int probe_hw_slice(AVCodecContext *, const uint8_t *, uint32_t);
#undef FF_HW_CALL
#define FF_HW_CALL(ctx, method, ...) probe_hw_##method(ctx, __VA_ARGS__)
#define probe_hw_start_frame probe_hw_start
#define probe_hw_decode_slice probe_hw_slice
"""
    # Enable both offered formats for this isolated simulation even on a build
    # without VAAPI; the real decoder registration keeps its native config.
    hooks+="\n#if CONFIG_VVC_VAAPI_HWACCEL\n#define PROBE_REAL_VAAPI 1\n#else\n#define PROBE_REAL_VAAPI 0\n#endif\n#undef CONFIG_VVC_VAAPI_HWACCEL\n#define CONFIG_VVC_VAAPI_HWACCEL 1\n"
    source=source.replace(anchor,hooks+"\n"+anchor,1)
    restore="#undef CONFIG_VVC_VAAPI_HWACCEL\n#define CONFIG_VVC_VAAPI_HWACCEL PROBE_REAL_VAAPI\n"
    source=source.replace("const FFCodec ff_vvc_decoder = {",restore+"const FFCodec ff_vvc_decoder = {",1)
    cleanup="".join(f"#undef {n}\n" for n in SERVICES)
    entry=tmp/(label+".c")
    entry.write_text(source+"\n"+cleanup+f'#include "{HERE / "probe.c"}"\n')
    obj=registered_object(build,rel,entry,tmp/(label+".o"))
    cmd=[w for w in link_line(build) if not w.endswith(".o")]
    exe=tmp/label
    cmd[1:1]=[obj]
    cmd[cmd.index("-o")+1]=exe
    subprocess.run(cmd,cwd=build,check=True)
    return exe


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("candidate",type=Path)
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    old,new=a.stock.resolve(),a.candidate.resolve()
    with tempfile.TemporaryDirectory(prefix="vive-vvc-access-") as where:
        tmp=Path(where)
        controls=[executable(old,tmp,"stock",False),executable(old,tmp,"corrected",True),executable(new,tmp,"checked",False)]
        states=[subprocess.check_output([x]) for x in controls]
        if len(set(states))!=1:
            raise AssertionError("NAL ordering, slice returns, dimensions, hardware callbacks or partial state differs")
        repair=[subprocess.check_output([x,"missing"],text=True) for x in controls]
        if repair[0]==repair[1] or repair[1]!=repair[2] or " => -1094995529 slices1 " not in repair[2]:
            raise AssertionError(repair)
    result={"fragments":states[0].count(b"access "),"observation_bytes":len(states[0]),
            "original_missing":repair[0].splitlines(),"corrected_missing":repair[2].splitlines()}
    text=json.dumps(result,indent=2)+"\n"
    if a.report:a.report.write_text(text)
    print(text,end="")


if __name__=="__main__":
    main()
