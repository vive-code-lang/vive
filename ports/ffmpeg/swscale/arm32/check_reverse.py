"""Compare registered ARM32 RGBA→NV12 callbacks with pristine and byte-store stock."""
import argparse
from contextlib import ExitStack
from itertools import product
import json
from pathlib import Path
import shlex
from shutil import copyfile
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from registered.check import probe


def byte_store_objects(stock, work):
    unit = Path("libswscale/arm")
    ref = work / "reference"
    (ref / unit).mkdir(parents=True)
    for name in ("rgb2yuv_neon_common.S", "rgb2yuv_neon_16.S", "rgb2yuv_neon_32.S"):
        copyfile(stock / "src" / unit / name, ref / unit / name)
    subprocess.run(["git", "apply", HERE / "rgba-store.patch"], cwd=ref, check=True)
    objects = []
    for bits in (16, 32):
        src = unit / f"rgb2yuv_neon_{bits}.S"
        target = str(src.with_suffix(".o"))
        recipe = subprocess.check_output(["make", "-nW", "src/" + str(src), "V=1", target], cwd=stock, text=True)
        cmd, = [shlex.split(s) for s in recipe.splitlines() if " -c " in s and str(src) in s]
        obj = ref / (str(bits) + ".o")
        for option, value in (("-o", obj), ("-MF", obj.with_suffix(".d")), ("-MT", obj)):
            cmd[cmd.index(option) + 1] = str(value)
        cmd[-1] = str(ref / src)
        subprocess.run(cmd, cwd=stock, check=True)
        objects.append(obj)
    return objects


def compare(stock, candidate, runner, widths, aligned):
    count = 0
    with ExitStack() as stack:
        procs = [stack.enter_context(subprocess.Popen([*runner, path], stdin=subprocess.PIPE,
                                                       stdout=subprocess.PIPE)) for path in (stock, candidate)]
        try:
            for case in product(widths, (1,2,3,6), range(8), range(4), range(3), range(2)):
                request = (" ".join(map(str, (*case, int(aligned)))) + "\n").encode()
                blobs = []
                for p in procs:
                    p.stdin.write(request)
                    p.stdin.flush()
                    blobs.append(p.stdout.read(12288 + 4))
                if len(blobs[0]) != 12292 or len(blobs[1]) != 12292:
                    raise RuntimeError(f"short native callback result for {case}")
                if blobs[0] != blobs[1]:
                    off = next(i for i,pair in enumerate(zip(*blobs)) if pair[0] != pair[1])
                    raise ValueError(f"{case}, byte {off}: stock {blobs[0][off]} Surface {blobs[1][off]}")
                count += 1
        finally:
            for p in procs:
                p.stdin.close()
        for p in procs:
            if p.wait():
                raise RuntimeError(f"{p.args} exited {p.returncode}")
    return count


def run(stock, vive, link, cc, runner, work):
    fixed = byte_store_objects(stock, work)
    paths = {}
    for name, build, lib, objects in (("stock",stock,None,()), ("reference",stock,None,fixed), ("checked",vive,link,())):
        path = work / (name + "-probe")
        configured = next(line.partition("=")[2] for line in (build / "ffbuild/config.mak").read_text().splitlines()
                          if line.startswith("CFLAGS="))
        machine = tuple(flag for flag in shlex.split(configured) if flag.startswith("-m"))
        probe(build, path, cc, lib, source=HERE / "reverse_probe.c", objects=objects,
              cflags=(*machine, *(("-static",) if runner else ())))
        paths[name] = path
    witness = subprocess.run([*runner,paths["stock"]], cwd=work, input=b"17 2 0 0 0 0 0\n",
                             stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    return {"pristine_unaligned_exit":witness.returncode,
            "pristine_aligned":compare(paths["stock"],paths["checked"],runner,(16,20,24,28,32,36,48,64),True),
            "byte_store_control":compare(paths["reference"],paths["checked"],runner,
                                         (16,17,18,19,20,23,29,30,31,32,35,48,65),False)}


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("stock","vive","link"):p.add_argument("--"+name,required=True,type=Path)
    p.add_argument("--cc",default="cc")
    p.add_argument("--runner",default="",help="Optional QEMU command with CPU selection")
    args=p.parse_args()
    with TemporaryDirectory() as temp:
        print(json.dumps(run(args.stock.resolve(),args.vive.resolve(),args.link.resolve(),args.cc,
                             shlex.split(args.runner),Path(temp)),indent=2))
