"""Compare partition scheduling and immutable masks to FFmpeg's private reference workers."""
import argparse
from pathlib import Path
import re
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CALLS = ("mc", "mc_scaled", "mc_uni_scaled", "luma_prof_uni", "luma_prof_bi", "pred_regular")


def bridges(work, src):
    source = (src / "libavcodec/vvc/inter.c").read_text()
    headers = "".join(line+"\n" for line in source.splitlines()[:33] if line.startswith("#include"))
    declarations = []
    for name in CALLS:
        match = re.search(r"^static void " + name + r"\(([^)]*)\)\s*\{", source, re.M)
        declarations.append("void observe_" + name + "(" + match[1] + ");")
    declarations.append("MvField *observe_mv(const VVCFrameContext *, int, int);")
    (work / "partition_spy.h").write_text("\n".join(declarations)+"\n")
    start = source.index("static int pred_get_refs(")
    gpm = source.index("static void pred_gpm_blk(", start)
    common = headers + '#include "partition_spy.h"\n' + source[start:gpm]
    common += "".join("#define "+n+" observe_"+n+"\n" for n in CALLS)
    common += "#define ff_vvc_get_mvf observe_mv\n"
    natives = source[gpm:source.index("static int ciip_derive_intra_weight",gpm)]
    affine = source.index("static void derive_affine_mvc(")
    natives += source[affine:source.index("static void predict_inter(",affine)]
    for name, body in (("stock", natives), ("checked", '#define ff_vvc_gpm_weights checked_weights\n'
                                          '#include "vvc_inter_partitions_adapter.h"\n#include "affine_adapter.h"\n')):
        wrapper = (f"void {name}_gpm(VVCLocalContext *lc);\nvoid {name}_affine(VVCLocalContext *lc);\n"
                   f"void {name}_gpm(VVCLocalContext *lc) {{ pred_gpm_blk(lc); }}\n"
                   f"void {name}_affine(VVCLocalContext *lc) {{ pred_affine_blk(lc); }}\n")
        (work/(name+".c")).write_text(common+body+wrapper)


def run(build, link, output):
    src = (build/"src").resolve()
    with tempfile.TemporaryDirectory(prefix="vvc-partition-") as temp:
        work = Path(temp)
        bridges(work,src)
        objects = []
        mk = [".PHONY: vvc-partition-objects", "vvc-partition-objects:"]
        common = f'-I"{src}" -I"{src}/libavcodec/vvc" -I"{work}" -I"{link}" -DHAVE_AV_CONFIG_H'
        for stem, source in (("driver",HERE/"check.c"), ("stock",work/"stock.c"),
                             ("checked",work/"checked.c"), ("weights",link/"gpm_weights.c")):
            flags = "-Dff_vvc_gpm_weights=checked_weights" if stem=="weights" else ""
            obj = work/(stem+".o")
            mk.append(f'\t$(CC) $(CPPFLAGS) $(CFLAGS) {common} {flags} -c "{source}" -o "{obj}"')
            objects.append(obj)
        makefile = work/"probe.mk"
        makefile.write_text("\n".join(mk)+"\n")
        subprocess.run(["make","-s","-f","Makefile","-f",makefile,"vvc-partition-objects"],cwd=build,check=True)
        lines = subprocess.check_output(["make","-snW","libavcodec/libavcodec.a","V=1","ffmpeg_g"],
                                        cwd=build,text=True)
        cmd, = (shlex.split(line) for line in lines.splitlines() if " -o ffmpeg_g " in line)
        cmd = [a for a in cmd if not (a.startswith("fftools/") and a.endswith(".o"))]
        executable = output or work/"probe"
        cmd[cmd.index("-o")+1] = executable
        cmd[1:1] = [*objects, build/"libavcodec/vvc/data.o", link/"libvive_vvc_inter_partitions.a"]
        subprocess.run(cmd,cwd=build,check=True)
        if output is None:
            subprocess.run([executable],check=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock",type=Path,help="Configured original FFmpeg build with the VVC decoder")
    cli.add_argument("link",type=Path,help="Checked partition archive, headers and generated masks")
    cli.add_argument("--output",type=Path,help="Write a probe to run on the target machine")
    a=cli.parse_args()
    run(a.stock.resolve(),a.link.resolve(),a.output.resolve() if a.output else None)
