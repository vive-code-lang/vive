"""Check HEVC quadtree visitation against the pinned decoder and decode real pictures."""
import argparse
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from avutil.backptr.build import recipe
from h26x.hevc_cu.build import ROOTS, library
from h26x.hevc_scaling.check import relink


def compile_decoder(stock, source, unit, output, flags):
    relative = Path("libavcodec/hevc/hevcdec.c")
    command = recipe(stock, source / relative, str(relative.with_suffix(".o")))
    for i, arg in enumerate(command):
        if arg.endswith("/hevc/hevcdec.c"):
            command[i] = unit
        elif arg.endswith("/hevc/hevcdec.o"):
            command[i] = output
        elif arg.endswith("/hevc/hevcdec.d"):
            command[i] = output.with_suffix(".d")
    command[1:1] = [*flags, "-I", source / "libavcodec/hevc", "-I", source / "libavcodec"]
    subprocess.run(command, cwd=stock, check=True)


def compare_blocks(stock, source, original, link, archive, out, cc):
    text = original.read_text()
    patched = (out / "source/libavcodec/hevc/hevcdec.c").read_text()
    start = patched.index("static av_always_inline void set_ct_depth(")
    end = patched.index("\n}", start) + 2
    (out / "checked_depth.h").write_text(patched[start:end] + "\n")
    for label, funcs in (("tree", ("static int hls_coding_quadtree(",)),
                         ("unit", ("static av_always_inline void set_ct_depth(", "static int hls_coding_unit("))):
        donor = []
        for marker in funcs:
            start = text.index(marker)
            end = text.index("\n}", start) + 2
            donor.append(text[start:end])
        (out / ("stock_" + label + ".h")).write_text("\n".join(donor) + "\n")
        results = []
        for mode in ("stock", "checked"):
            probe = out / (mode + "-" + label)
            obj = probe.with_suffix(".o")
            flags = ["-I", out, "-I", link, "-DVIVE_TEST_CODING_TREE=" + str(int(mode == "checked"))]
            compile_decoder(stock, source, HERE / (label + "_probe.c"), obj, flags)
            subprocess.run([cc, obj, *([archive] if mode == "checked" else []), "-o", probe], check=True)
            results.append(subprocess.run([probe], capture_output=True, check=True))
        a, b = results
        assert a.stdout == b.stdout, f"{label} callback order, state or output differs"
        assert a.stderr == b.stderr
        print(b.stderr.decode().strip(), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--native", type=Path, default=PORT.parents[1] / "core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default="cc")
    p.add_argument("streams", type=Path, nargs="*")
    args = p.parse_args()
    stock, out = args.stock.resolve(), args.out.resolve()
    source = (stock / "src").resolve()
    rel = Path("libavcodec/hevc/hevcdec.c")
    changed = out / "source" / rel
    changed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source / rel, changed)
    subprocess.run(["git", "apply", "--include=" + str(rel), HERE / "ffmpeg.patch"],
                   cwd=out / "source", check=True)
    link = out / "link"
    archive = library(link, args.native.resolve(), args.cc, PORT.parents[1] / "core/runtime")
    obj = out / "hevcdec.o"
    compile_decoder(stock, source, changed, obj, ["-DCONFIG_LIBVIVE_HEVC_CU=1", "-I", link])
    imports = subprocess.check_output(["nm", "-u", obj], text=True)
    assert all("vive_" + name in imports for name in ROOTS)
    exe = out / "ffmpeg"
    relink(stock, obj, exe, (archive,))
    compare_blocks(stock, source, source / rel, link, archive, out, args.cc)
    for stream in args.streams:
        command = ["-v", "error", "-threads", "1", "-f", "hevc", "-i", stream, "-map", "0:v", "-f", "framemd5", "-"]
        a, b = (subprocess.check_output([program, *command]) for program in (stock / "ffmpeg", exe))
        frames = sum(line.startswith(b"0,") for line in a.splitlines())
        assert a == b and frames, stream
        print(f"{stream.name}: {frames} frame records matched", flush=True)


if __name__ == "__main__":
    main()
