"""Compare public SwsVector data, logging and allocation refusal against stock FFmpeg."""
import argparse
from contextlib import ExitStack
import itertools
import math
from pathlib import Path
import shlex
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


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
        opts = ["-I", link] if link else []
        subprocess.run([cc, "-std=c17", "-O3", "-fPIC", "-fwrapv", "-DHAVE_AV_CONFIG_H",
                        "-D_GNU_SOURCE", "-D_DARWIN_C_SOURCE", "-DPIC", *includes, *opts,
                        "-include", HERE / "fault.h", "-c", src / "libswscale/utils.c", "-o", obj],
                       check=True)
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


def stock_nan_lanes(stock, case, records, witnesses):
    """Accept an alternate NaN only when stock returns both exact payloads for these operands."""
    op, n, pattern, _, params = case
    if (op not in ("s", "n") or not math.isnan(params[0]) or records[0][:8] != records[1][:8]
            or any(len(r) != 8 + n * 8 for r in records)):
        return 0
    src = response(stock, ("a", n, pattern, 0, ()), 0)
    differences = 0
    for at in range(8, len(src), 8):
        results = [r[at:at + 8] for r in records]
        if results[0] == results[1]:
            continue
        operand = src[at:at + 8]
        value, = struct.unpack("=d", operand)
        if not math.isnan(value):
            return 0
        key = struct.pack("=d", params[0]), operand
        if key not in witnesses:
            seen = set()
            for length in (1, 257):
                data = response(stock, ("w", length, 0, 0, (params[0], value)), 0)
                seen.update(data[i:i + 8] for i in range(8, len(data), 8))
            witnesses[key] = seen
        if any(v not in witnesses[key] for v in results):
            return 0
        differences += 1
    return differences


def compare(children, case, witnesses, fail=0):
    got = [response(proc, case, fail) for proc in children]
    alternate = 0
    if got[0] != got[1]:
        alternate = stock_nan_lanes(children[0], case, got, witnesses)
    if got[0] != got[1] and not alternate:
        off = next((i for i, (a, b) in enumerate(zip(*got)) if a != b), min(map(len, got)))
        raise ValueError(f"{case} failed allocation {fail}, response byte {off}: "
                         f"stock {got[0][off:off+8].hex()}, Vive {got[1][off:off+8].hex()}")
    return struct.unpack("=i", got[0][:4])[0], alternate


def run(exes, fault):
    done = denied = alternatives = 0
    witnesses = {}
    with ExitStack() as stack:
        children = [stack.enter_context(subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                    for exe in exes]
        try:
            for case in cases():
                calls, alternate = compare(children, case, witnesses)
                alternatives += alternate
                done += 1
                if fault and case[0] in ("a", "g", "d") and not case[3]:
                    for fail in range(1, calls + 1):
                        compare(children, case, witnesses, fail)
                        denied += 1
        finally:
            for proc in children:
                proc.stdin.close()
                proc.stdout.close()
        for proc in children:
            if proc.wait():
                raise RuntimeError(f"{proc.args} exited {proc.returncode}")
    return done, denied, alternatives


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
            count, failures, alternatives = run(exes, fault)
            print(f"{count} public vector cases, {failures} individually denied allocations "
                  f"({'fault-instrumented' if fault else 'ordinary'} build), "
                  f"{alternatives} differing dual-NaN lanes reproduced in stock")
