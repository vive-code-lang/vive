"""Compare modern sws_scale_frame graphs in independent FFmpeg processes."""
import argparse
from contextlib import ExitStack
import errno
import json
from pathlib import Path
import shlex
import struct
import subprocess
from tempfile import TemporaryDirectory

import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from vector_check import compare_vectors


def build_one(build, link, exe, cc, source):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    args = [cc, "-O2", "-std=c11", "-I", build, "-I", (build / "src").resolve(), HERE / source,
            build / "libswscale/libswscale.a", build / "libavutil/libavutil.a"]
    if link:
        args += ["-L", link]
    for name in ("swscale", "avutil"):
        args.extend(shlex.split(config["EXTRALIBS-" + name]))
    subprocess.run([*args, "-o", exe], check=True)


def cases():
    for threads in (1, 3):
        for w, h in ((17, 9), (33, 18)):
            for fmt in ("gray", "rgb24", "yuv420p", "yuv444p", "gbrp", "gbrap", "pal8"):
                for sp, dp in ((0, 0), (13, 25), (32, 32), (32, 7)):
                    yield threads, 0, fmt, fmt, w, h, w, h, 1, 0, 0, sp, dp
                for held in (0, 2):
                    for si in (0, 15, 5):
                        yield threads, 0, fmt, fmt, w, h, w, h, held, si, 0, 17, 0
            pairs = (("0rgb", "rgba"), ("rgb0", "bgra"), ("bgr0", "argb"), ("0bgr", "abgr"),
                     ("gbrp", "gbrap"), ("gbrap", "gbrp"), ("gray", "gbrp"),
                     ("rgb24", "bgr24"), ("gbrp10le", "gbrap10le"),
                     ("monob", "gray"), ("monow", "gray"), ("gray", "monob"),
                     ("gray", "monow"), ("rgb4", "rgb24"), ("rgb24", "bgr4"), ("pal8", "rgba"))
            pairs += tuple((a, b) for depth in (10, 12, 14, 16)
                           for a, b in ((f"gbrap{depth}le", f"gbrp{depth}le"),
                                        (f"gbrp{depth}le", f"gbrap{depth}le")) if (a, b) not in pairs)
            for sf, df in pairs:
                for unstable in (0, 1):
                    for sp, dp in ((0, 0), (7, 13), (32, 32)):
                        yield threads, unstable, sf, df, w, h, w, h, 1, 0, 0, sp, dp
                    yield threads, unstable, sf, df, w, h, w + 6, h + 3, 1, 5, 10, 23, 16


def record(stream):
    head = stream.read(8)
    if len(head) != 8:
        raise EOFError("public-frame client stopped before the next observation")
    length, = struct.unpack("=Q", head)
    data = stream.read(length)
    if len(data) != length:
        raise EOFError("short public-frame observation")
    return data


def compare_programs(a, b):
    header = struct.Struct("=6i")
    at = 0
    while at < len(a):
        op, src, dst, variant, rc, size = header.unpack_from(a, at)
        if a[at:at + header.size] != b[at:at + header.size]:
            raise ValueError(f"admission differs for op {op} {src}->{dst} variant {variant}, stock {rc}")
        at += header.size
        expected, actual = a[at:at + size], b[at:at + size]
        if expected != actual:
            off = next((i for i, (x, y) in enumerate(zip(expected, actual)) if x != y), min(map(len, (expected, actual))))
            cell = off & ~3
            raise ValueError(f"op {op} {src}->{dst} variant {variant} at byte {off}: "
                             f"stock {expected[cell:cell+4].hex()}, Vive {actual[cell:cell+4].hex()}")
        at += size
    if at != len(b):
        raise ValueError("operation program counts differ")


def compare(stock, vive):
    frames = compiled = signed_copies = staged = fields = reused = retries = declined = 0
    for cpu in ("0", "1"):
        with ExitStack() as children:
            pair = [children.enter_context(subprocess.Popen([exe, cpu], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                    for exe in (stock, vive)]
            try:
                def comparisons():
                    for case in cases():
                        control = case
                        if case[2] != case[3]:
                            # Partial operation blocks and legacy vector stores both reach
                            # padding in the independent native backend. Give the oracle
                            # ample pitch and compare the identical logical pixel window.
                            sp = 256 if case[1] and case[4:6] == case[6:8] else case[11]
                            control = (*case[:11], sp, 256)
                        yield (*control, 0, 1, 0), (*case, 0, 1, 0)
                    for threads in (1, 3):
                        for h in (18, 23):
                            for first in (1, 2):
                                for loc in range(7):
                                    for sf, df in (("yuv420p", "rgb24"), ("yuv422p", "gbrp10le")):
                                        case = (threads, 0, sf, df, 35, h, 29, 20, 1, 0, 0, 17, 9, first, loc, 0)
                                        yield case, case
                    for profile in range(1, 6):
                        for sf, df in (("rgba", "gbrp"), ("rgb24", "gray")):
                            case = (1, 0, sf, df, 17, 9, 19, 13, 1, 0, 0, 5, 7, 0, 1, profile)
                            yield case, case
                    for sf, df in (("yuv420p", "rgb24"), ("rgb24", "gray")):
                        for storage in (0, 1):
                            case = (1, 0, sf, df, 17, 9, 25, 13, storage, 0, 0, 32, 32, 0, 1, 8)
                            yield case, case
                    for fmt in ("yuv420p", "gbrap"):
                        case = (1, 0, fmt, fmt, 17, 9, 17, 9, 0, 0, 0, 13, 0, 0, 1, 9)
                        yield case, case
                    for profile in (6, 7):
                        case = (3, 0, "monob", "gray", 17, 9, 17, 9, 1, 0, 0, 0, 0, 0, 1, profile)
                        yield case, case
                    for w, h in ((17, 1), (33, 1), (63, 7), (64, 9), (65, 1), (129, 9)):
                        case = (1, 1, "0rgb", "rgba", w, h, w, h, 1, 0, 0, 0, 0, 0, 1, 0)
                        yield (*case[:11], 256, 256, *case[13:]), case
                    # The pinned no-op copy computes a memcpy size from the
                    # signed pitches. Compare its positive-pitch result with
                    # the same logical source and destination in either order.
                    for fmt in ("gray", "rgb24", "gbrp", "yuv420p"):
                        for sp, dp in ((3, 13), (19, 19), (32, 7)):
                            for si, di in ((15, 0), (0, 15), (5, 10), (15, 15)):
                                control = (1, 0, fmt, fmt, 17, 19, 17, 19, 3, 0, 0, sp, dp)
                                yield (*control, 0, 1, 0), (*control[:9], si, di, sp, dp, 0, 1, 0)
                for control, case in comparisons():
                    for p, spec in zip(pair, (control, case)):
                        p.stdin.write((" ".join(map(str, spec)) + "\n").encode())
                        p.stdin.flush()
                    for attempt in range(3 if case[-1] in (5, 6, 7, 9) else 2):
                        try:
                            a, b = (record(p.stdout) for p in pair)
                        except EOFError as e:
                            raise RuntimeError(f"{case}, CPU {cpu}, frame {attempt}: {e}") from e
                        if case[-1] == 7 and attempt == 1:
                            # Stock allocates an empty destination, Vive allocates
                            # cached staging for the supplied tight destination.
                            # Those failure points preserve different AVFrame fields.
                            if not all(struct.unpack_from("=i", record)[0] == -errno.ENOMEM for record in (a, b)):
                                raise ValueError(f"{case}: stage allocation did not report ENOMEM")
                        elif a != b:
                            pos = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                            raise ValueError(f"{case}, CPU {cpu}, frame {attempt}: first difference at byte {pos}")
                        result, *_, selected = struct.unpack_from("=7i", a)
                        expect_nomem = case[-1] in (5, 7, 9) and attempt == 1
                        bit_format = {"rgb4", "bgr4"}.intersection(case[2:4])
                        unsupported = bool(bit_format) and result == -errno.ENOTSUP
                        if expect_nomem != (result == -errno.ENOMEM) or (result < 0 and not (expect_nomem or unsupported)):
                            raise ValueError(f"{case}: stock sws_scale_frame returned {result}")
                        declined += unsupported
                        compiled += selected
                        frames += 1
                        signed_copies += control != case and case[8] == 3
                        staged += control != case and case[2] != case[3]
                        fields += bool(case[13])
                        reused += attempt > 0
                        retries += case[-1] in (5, 7, 9) and attempt == 2
            finally:
                for p in pair: p.stdin.close()
            for p in pair:
                if p.wait():
                    raise RuntimeError(f"frame client exited {p.returncode}")
    return {"public_frames": frames, "observed_copy_backend_compiles": compiled,
            "signed_copy_orientation_controls": signed_copies, "padded_conversion_controls": staged,
            "interlaced_frames": fields, "stock_unsupported_packed_formats": declined, "cpu": ["scalar", "native"],
            "threads": [1, 3], "warm_context_frames": reused, "recovered_allocation_failures": retries}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    p.add_argument("--link", type=Path, required=True)
    p.add_argument("--cc", default="clang")
    args = p.parse_args()
    with TemporaryDirectory(prefix="vive-sws-graph-") as tmp:
        stock, vive = (Path(tmp) / name for name in ("stock", "vive"))
        unstable = all("#define CONFIG_UNSTABLE 1" in (build / "config.h").read_text().splitlines()
                       for build in (args.stock, args.vive))
        sources = ("frames.c", "operations.c", "rewrites.c", "guarded.c", "admission.c", "diagnostics.c") if unstable else ("frames.c", "guarded.c", "admission.c")
        for src in sources:
            for build, link, exe in ((args.stock, None, stock), (args.vive, args.link.resolve(), vive)):
                build_one(build.resolve(), link, exe, args.cc, src)
            if src == "frames.c":
                evidence = compare(stock, vive)
            else:
                pairs = [subprocess.run([exe], capture_output=True) for exe in (stock, vive)]
                for run in pairs:
                    if run.returncode:
                        raise RuntimeError(f"{run.args[0]} exited {run.returncode}: {run.stderr.decode().strip()}")
                if src == "diagnostics.c":
                    if pairs[0].stdout != pairs[1].stdout:
                        raise ValueError("operation diagnostic levels, callback boundaries or text differ")
                    evidence["diagnostic_bytes"] = len(pairs[0].stdout)
                    continue
                compare_programs(pairs[0].stdout, pairs[1].stdout)
                key = {"operations.c": "compiled_operation_programs", "rewrites.c": "optimized_operation_lists",
                       "guarded.c": "protected_frame_windows", "admission.c": "admission_outcomes"}[src]
                evidence[key] = int(pairs[0].stderr.splitlines()[-1].split()[0])
        if unstable:
            kernels = compare_vectors(args.stock.resolve(), args.link.resolve(), Path(tmp), args.cc)
            if kernels is not None:
                evidence["x86_kernel_chains"] = kernels
        evidence["framework"] = "unstable-enabled" if unstable else "stable-only"
        print(json.dumps(evidence, indent=2))
