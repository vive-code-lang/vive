"""Compare public SwsVector data, logging and allocation refusal against stock FFmpeg."""
import argparse
from contextlib import ExitStack
import itertools
import math
from pathlib import Path
import shlex
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.instrument import interpose_utils


def executable(build, link, cc, target, fault):
    src = (build / "src").resolve()
    cfg = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
               if "=" in line and not line.startswith("#"))
    includes = ["-I", build, "-I", src]
    objs = []
    if fault:
        # Only the vector implementation is interposed. The process allocator
        # and the other linked library objects retain their ordinary behavior.
        obj = target.with_suffix(".o")
        interpose_utils(build, link, cc, obj, HERE / "fault.h")
        objs.append(obj)
    defines = ["-DSWV_FAULT_BUILD"] if fault else []
    cmd = [cc, "-std=c11", "-O2", "-D_GNU_SOURCE", "-D_DARWIN_C_SOURCE", *defines, *includes,
           HERE / "probe.c", *objs, build / "libswscale/libswscale.a", build / "libavutil/libavutil.a"]
    if link:
        cmd += ["-L", link]
    for lib in ("swscale", "avutil"):
        cmd += shlex.split(cfg["EXTRALIBS-" + lib])
    subprocess.run([*cmd, "-o", target], check=True)


def cases():
    for n in (-1, 0, 1, 2, 17, 268435456):
        yield "a", n, 0, 0, ()
    for v, q in itertools.product((-1.0, -0.0, 0.0, .125, .5, 1.0, 1.5, 3.75,
                                   16.5, math.inf, math.nan), (-1.0, 0.0, 0.5, 1.0, 3.0, 7.25)):
        yield "g", 0, 0, 0, (v, q)
    for op, n, pat, x in itertools.product(("s", "n"), (1, 2, 7, 32), range(6),
                                            (-3.125, -0.0, 0.0, 1.0, 5.0, math.inf, math.nan)):
        yield op, n, pat, 0, (x,)
    # Distinct NaNs distinguish a native vector lane from the scalar tail.
    # Compare public output exactly for short, aligned and mixed lengths.
    quiet = [struct.unpack(">d",bytes.fromhex(x))[0] for x in ("7ff8000000004455","7ff800000000127a")]
    for length in (1,7,8,13,17,33,257):
        yield "w", length, 0, 0, tuple(quiet)
    for z in ((0, 0, 0, 0, 0, 0), (.25, 1.75, .3, -.4, 2.5, -3.5),
              (0, 2.0, -1, 3, -1.75, .25), (1.25, 0, .8, 0, .125, 3.5),
              (-1, 2, 0, 0, 0, 0), (1, -1, 0, 0, 0, 0),
              (2, 1, math.nan, 0, 0, 0), (0, 0, 0, math.inf, -0., -0.)):
        for verbose in (0, 1):
            yield "d", 0, 0, verbose, z


def response(proc, case, fail):
    op, n, pattern, verbose, params = case
    bits = [struct.pack(">d", x).hex() for x in params]
    line = f"{op} {n} {pattern} {verbose} {fail} " + " ".join(bits + ["0"] * (6 - len(bits)))
    proc.stdin.write((line + "\n").encode())
    proc.stdin.flush()
    raw = proc.stdout.read(8)
    if len(raw) != 8:
        raise RuntimeError(f"{proc.args} exited {proc.poll()} for {line}")
    size, = struct.unpack("=Q", raw)
    record = proc.stdout.read(size)
    if len(record) != size:
        raise EOFError(f"truncated public result for {line}")
    return record


def compare(children, case, fail=0):
    got = [response(proc, case, fail) for proc in children]
    if got[0] != got[1]:
        off = next((i for i, (a, b) in enumerate(zip(*got)) if a != b), min(map(len, got)))
        raise ValueError(f"{case} failed allocation {fail}, response byte {off}: "
                         f"stock {got[0][off:off+8].hex()}, Vive {got[1][off:off+8].hex()}")
    return struct.unpack("=i", got[0][:4])[0]


def run(exes, fault):
    done = denied = 0
    with ExitStack() as stack:
        children = [stack.enter_context(subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                    for exe in exes]
        try:
            for case in cases():
                calls = compare(children, case)
                done += 1
                if fault and case[0] in ("a", "g", "d") and not case[3]:
                    for fail in range(1, calls + 1):
                        compare(children, case, fail)
                        denied += 1
        finally:
            for proc in children:
                proc.stdin.close()
                proc.stdout.close()
        for proc in children:
            if proc.wait():
                raise RuntimeError(f"{proc.args} exited {proc.returncode}")
    return done, denied


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--link", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        for fault in (False, True):
            exes = [Path(tmp) / (name + ("-fault" if fault else "")) for name in ("stock", "vive")]
            executable(args.stock.resolve(), None, args.cc, exes[0], fault)
            executable(args.vive.resolve(), args.link.resolve(), args.cc, exes[1], fault)
            count, failures = run(exes, fault)
            print(f"{count} public vector cases, {failures} individually denied allocations "
                  f"({'fault-instrumented' if fault else 'ordinary'} build), all result bits exact")
