"""Compare the VVC registered picture lifecycle and real streams with pinned FFmpeg."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT/"upstream")]
from qoi_upstream_check import link_line
from upstream.registered_client import registered_object
from h26x.h274.grain_check import decode as grain_frames
from h26x.h274_hash.check import decode as hash_frames
from h26x.vvc_sei.check import media as metadata_frames

SERVICES = ("ff_vvc_sei_decode", "ff_vvc_set_new_ref", "ff_h2645_sei_to_frame", "av_film_grain_params_select",
            "ff_thread_get_buffer", "av_frame_copy_props", "ff_vvc_bump_frame", "ff_vvc_output_frame",
            "ff_vvc_frame_rpl", "ff_vvc_frame_thread_init", "ff_vvc_unref_frame", "ff_h274_apply_film_grain",
            "ff_aom_apply_film_grain", "ff_h274_hash_init", "ff_h274_hash_verify")


def direct(build, tmp, label):
    rel = Path("libavcodec/vvc/dec.c")
    source = (build/"src"/rel).read_text()
    declarations = [f"extern __typeof__({n}) probe_{n};\n#define {n} probe_{n}\n" for n in SERVICES]
    anchor = "#if CONFIG_LIBVIVE_VVC_PICTURE_TABLES" if "#if CONFIG_LIBVIVE_VVC_PICTURE_TABLES" in source else "#define TAB_MAX 32"
    source = source.replace(anchor, "".join(declarations) + "\n" + anchor, 1)
    entry = tmp/(label+".c")
    entry.write_text(source + f'\n#include "{HERE / "probe.c"}"\n')
    obj = registered_object(build, rel, entry, tmp/(label+".o"))
    cmd = [arg for arg in link_line(build) if not arg.endswith(".o")]
    executable = tmp/label
    cmd[1:1] = [obj]
    cmd[cmd.index("-o")+1] = executable
    subprocess.run(cmd, cwd=build, check=True)
    return subprocess.check_output([executable])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("candidate",type=Path)
    p.add_argument("--picture-hash",type=Path,help="VVC PHSH_B_1.bit")
    p.add_argument("--film-grain",type=Path,help="8-bit VVC CodingToolsSets_A_2.bit")
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    old,new=a.stock.resolve(),a.candidate.resolve()
    with tempfile.TemporaryDirectory(prefix="vive-vvc-pictures-") as d:
        tmp=Path(d)
        stock=direct(old,tmp,"stock")
        checked=direct(new,tmp,"surface")
        if stock!=checked:
            raise AssertionError("VVC frame state, return status or service ordering differs")
    result={"begin_cases":stock.count(b"begin "), "end_cases":stock.count(b"end "),
            "observation_bytes":len(stock)}
    if a.picture_hash:
        result["hashes"]=hash_frames(old,new,a.picture_hash)
        result["metadata"]=metadata_frames(old,new,a.picture_hash)
    if a.film_grain:
        result["grain"]=grain_frames(old,new,a.film_grain,"vvc")
    out=json.dumps(result,indent=2)+"\n"
    if a.report:a.report.write_text(out)
    print(out,end="")


if __name__ == "__main__":
    main()
