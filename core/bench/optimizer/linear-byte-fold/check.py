"""Compare complete scalar and native frames across block edges, tails and short views."""
import argparse
import os
from pathlib import Path
import random
import runpy
import subprocess
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
check = runpy.run_path(str(HERE.parent / "fixed-byte-bounds/check.py"))["check"]

def frames(transform, post_test=False):
    rng = random.Random(84710)
    for size in (0, 1, 15, 16, 17, 31, 32, 33, 48, 63, 64, 65, 79, 80, 81, 128, 129, 193):
        for stop in sorted({0, size // 2, size, size + 1}):
            for seed in (0, 0xAF3312F1, 0x400000012, (1 << 64) - 1):
                data = rng.randbytes(size)
                state, octet, key = seed, 0, 0
                limit = max(stop, 1) if post_test else stop
                for octet in data[:limit]:
                    key = transform((state ^ octet) & 255)
                    state = (state >> 8) ^ key
                after = bytearray(data)
                if size < limit and size:
                    after[0] = state & 255
                result = state ^ octet ^ key if limit <= size else None
                yield "fold", data, stop, seed, result, bytes(after)

def check_foreign_names(core, cc, work):
    source = work/"providers.vive"
    source.write_text(f"""import {os.path.relpath(core/"std/crc32.vive", work)}
private foreign trusted nounwind proc keep c vv_fold_products in n:word ok n err n
private foreign trusted nounwind proc echo c vv_fold_lane in n:word ok n err n
proc observe in data:bytes n:word ok = err =
  call crc32_ieee_update data n ?
  call keep n ?
  call echo n ?
  return ok
end
""")
    checksum = zlib.crc32(bytes(range(128))) ^ 0xffffffff
    for mode, symbols in (("export",["vive_obs"]), ("export-local",["vive_a","vive_b"])):
        pairs = [arg for name in symbols for arg in ("observe",name)]
        code = subprocess.check_output([core/".lake/build/bin/nativeC",mode,source,*pairs,
            "--trust-foreign-module",source],cwd=core,text=True)
        unit = work/(mode+".c")
        unit.write_text(code + """
static uint64_t received;
bool vv_fold_products(uint64_t n) { received = n; return true; }
bool vv_fold_lane(uint64_t n) { return received == n; }
int main(void) {
  uint8_t data[128];
  for (size_t i = 0; i < sizeof data; ++i) data[i] = (uint8_t)i;
""" + "".join(f"  if (!{name}(data, sizeof data, UINT32_MAX) || received != {checksum}u) return 1;\n"
                 for name in symbols) + "  return 0;\n}\n")
        exe = work/mode
        subprocess.run([cc,"-O2","-std=c11","-I",core/"runtime",unit,"-o",exe],check=True)
        subprocess.run([exe],check=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    core = HERE.parents[2]
    source = (HERE / "fold.vive").read_text()
    linear = lambda x: x ^ (x << 13)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        def run(source, transform, post_test=False):
            build = work / source.stem
            build.mkdir()
            check(core, args.cc, build, source, list(frames(transform, post_test)))

        run(HERE/"fold.vive", linear)
        post = work/"post.vive"
        post.write_text(source.replace("scan:\n  lt at stop -> read done\nread:", "scan:")
                        .replace("jump scan", "lt at stop -> scan done"))
        run(post, linear, post_test=True)
        literal = work/"literal.vive"
        literal.write_text("import storage\nprivate table transform u32\n  " +
            " ".join(str(linear(x)) for x in range(256)) + "\nend\n\nproc fold" + source.split("\nproc fold",1)[1])
        run(literal, linear)
        def feedback(x):
            for _ in range(8):
                x = (x >> 1) ^ (0xA997F4D1 if x & 1 else 0)
            return x
        reflected = work/"reflected.vive"
        reflected.write_text("import storage\nprivate table transform u32\n  " +
            " ".join(str(feedback(x)) for x in range(256)) + "\nend\n\nproc fold" + source.split("\nproc fold",1)[1])
        run(reflected, feedback)
        nonlinear = work/"nonlinear.vive"
        nonlinear.write_text(source.replace("xor value value high", "add value value high\n  add value value 17"))
        run(nonlinear, lambda x: x + (x << 13) + 17)
        check_foreign_names(core,args.cc,work)

if __name__ == "__main__":
    main()
