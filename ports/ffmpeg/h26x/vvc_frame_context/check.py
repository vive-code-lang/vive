"""Compare VVC frame-context allocation and decoded reference ownership with pinned FFmpeg."""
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

SERVICES = ("av_frame_alloc", "av_refstruct_pool_alloc", "av_frame_ref", "pic_arrays_init",
            "ff_vvc_dsp_init", "ff_videodsp_init", "ff_vvc_sei_replace")

def direct(build, tmp, label):
    rel = Path("libavcodec/vvc/dec.c")
    source = (build/"src"/rel).read_text()
    declarations = [f"extern __typeof__({n}) probe_{n};\n#define {n} probe_{n}\n" for n in SERVICES]
    anchor = "#if CONFIG_LIBVIVE_VVC_FRAME_CONTEXT" if "#if CONFIG_LIBVIVE_VVC_FRAME_CONTEXT" in source else "static int ref_frame("
    source = source.replace(anchor, "".join(declarations) + "\n" + anchor, 1)
    source += "\n" + "".join(f"#undef {n}\n" for n in SERVICES)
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vvc-frame-context-") as d:
        tmp = Path(d)
        old = direct(args.stock.resolve(), tmp, "stock")
        if old != direct(args.candidate.resolve(), tmp, "checked"):
            raise AssertionError("VVC reference bytes, ownership, refusal or cleanup differ")
    result = {"allocation_and_cleanup_histories": old.count(b"open "),
              "reference_transfers": old.count(b"setup "), "observation_bytes": len(old)}
    out = json.dumps(result, indent=2) + "\n"
    if args.report:
        args.report.write_text(out)
    print(out, end="")


if __name__ == "__main__":
    main()
