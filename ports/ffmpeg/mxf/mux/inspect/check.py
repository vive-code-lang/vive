"""Compare original and registered MXF packet inspection state, including refusals."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shlex
import subprocess

HERE = Path(__file__).resolve().parent


def command(build, changed, target, pattern):
    out = subprocess.check_output(["make", "-snW", changed, "V=1", target], cwd=build, text=True)
    return next(shlex.split(line) for line in out.splitlines() if pattern in line)


def build_tool(build, source, dest, link, cc, ld, program):
    dest.mkdir(parents=True, exist_ok=True)
    flags = []
    if link:
        flags.extend(["-DCONFIG_LIBVIVE_MXF_INSPECT=1", "-I" + str(link)])
    original = (build / "src").resolve()
    c = cc.copy()
    c[1:1] = [*flags, "-I" + str(source / "libavformat"), "-I" + str(original / "libavformat")]
    obj = dest / (program + ".o")
    c[c.index("-o") + 1] = str(obj)
    c[c.index("-MF") + 1] = str(obj.with_suffix(".d"))
    c[-1] = str(HERE / "check.c" if program == "compare" else source / "libavformat/mxfenc.c")
    subprocess.run(c, cwd=build, check=True)
    c = ld.copy()
    if program == "compare":
        c = [v for v in c if not (v.endswith(".o") and "fftools/" in v)]
    exe = dest / program
    c[c.index("-o") + 1] = str(exe)
    at = next(i for i,v in enumerate(c) if v == "-lavformat" or v.endswith("/libavformat.a"))
    c.insert(at, str(obj))
    if link:
        c.append(str(link / "libvive_mxf_inspect.a"))
    subprocess.run(c, cwd=build, check=True)
    return exe


def main():
    a = ArgumentParser(description=__doc__)
    a.add_argument("stock", type=Path, help="configured stock FFmpeg build")
    a.add_argument("patched", type=Path, help="source with the MXF inspection patch applied")
    a.add_argument("link", type=Path, help="external or caller-local provider installation")
    a.add_argument("out", type=Path)
    args = a.parse_args()
    b, src, link, out = (x.resolve() for x in (args.stock,args.patched,args.link,args.out))
    cc = command(b,"src/libavformat/mxfenc.c","libavformat/mxfenc.o"," -c ")
    ld = command(b,"libavformat/libavformat.a","ffmpeg_g"," -o ffmpeg_g ")
    modes = [(b / "src",out / "stock",None), (src,out / "candidate",link)]
    with ThreadPoolExecutor() as pool:
        exes = list(pool.map(lambda mode: build_tool(b,*mode,cc,ld,"compare"), modes))
    data = [subprocess.check_output([exe]).splitlines() for exe in exes]
    if data[0] != data[1]:
        bad = [(a,b) for a,b in zip(*data) if a != b]
        raise AssertionError(f"{len(bad)} differing states, first {bad[:3]}")
    invalid = [subprocess.run([exe,"invalid"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode for exe in exes]
    if invalid[0] >= 0 or invalid[0] != invalid[1]:
        raise AssertionError(f"native FFV1 version precondition {invalid}")
    print(f"{len(data[0])} inspector state comparisons passed across seven codecs, FFV1 precondition {invalid[0]}")


if __name__ == "__main__":
    main()
