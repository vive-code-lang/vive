"""Compare dispatched horizontal and range intermediates, including the vector tail."""
import argparse
from collections import Counter
from contextlib import ExitStack
import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.frame_checks import record
from swscale.registered.check import probe


def cases():
    formats = (("gray", "gray"), ("gray", "gray16le"), ("gray16le", "gray"), ("gray16le", "gray16be"),
               ("yuv420p9le", "yuv422p"), ("yuv420p10be", "yuv444p14le"),
               ("yuv422p12le", "yuv420p16le"), ("gbrp14le", "yuv444p"),
               ("rgb24", "yuv420p16le"), ("grayf32le", "gray16le"))
    widths = (*range(1, 20), 24, 31, 32, 33)
    for sf, df in formats:
        for dw in widths:
            for flags, sw in ((16, dw + 5), (2, dw + 7), (4, 2 * dw + 1), (512, 3 * dw + 1)):
                for data in (0, 1, 2):
                    yield sf, df, sw, dw, flags, 0, 0, data
    for sf, df in (("gray", "gray"), ("gray16le", "gray16le"), ("yuv420p", "yuv444p"),
                   ("yuv420p10be", "yuv444p14le"), ("yuv444p16le", "yuv422p16le")):
        for dw in widths:
            for full in (0, 1):
                yield sf, df, dw + 7, dw, 2, full, 1, 0


def row_buffers(data, mode):
    src_bits, dst_bits, ytaps, ctaps, yw, cw, chroma = struct.unpack_from("<7i", data)
    bytes_ = 2 if dst_bits <= 14 else 4
    at = 28
    for plane, width, taps in (("y", yw, ytaps), ("u", cw, ctaps), ("v", cw, ctaps)):
        if (plane != "y" and not chroma) or (plane == "v" and not mode):
            break
        end = at + (width + 32) * bytes_
        yield (plane, src_bits, dst_bits, taps, width, bytes_), memoryview(data)[at:end]
        at = end
    if at != len(data):
        raise ValueError("unexpected number of returned row bytes")


def policies():
    if platform.machine() in ("x86_64", "AMD64"):
        return ("scalar", "sse2", "ssse3", "sse4", "gather", "no-gather", "native")
    if platform.machine() == "loongarch64":
        return ("scalar", "lsx", "native")
    if platform.machine().startswith(("ppc", "powerpc")):
        return ("scalar", "altivec", "native")
    return ("scalar", "native")


def compare(stock, vive, cpus):
    counts, mismatches = Counter(), {}
    for cpu in cpus:
        with ExitStack() as stack:
            pair = [stack.enter_context(subprocess.Popen([exe, cpu], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                    for exe in (stock, vive)]
            try:
                for case in cases():
                    a, b = (record(proc, case, byte_order="<") for proc in pair)
                    if a == b:
                        if a:
                            counts["range" if case[6] else "horizontal"] += 1
                        else:
                            counts["no_callback"] += 1
                        continue
                    if not a or not b or a[:28] != b[:28]:
                        raise ValueError(f"{cpu} context shape differs for {case}: {a[:28]!r} / {b[:28]!r}")
                    for (meta, left), (_, right) in zip(row_buffers(a, case[6]), row_buffers(b, case[6])):
                        if left == right:
                            continue
                        plane, sb, db, taps, width, unit = meta
                        i = next(i for i, values in enumerate(zip(left, right)) if values[0] != values[1]) // unit
                        key = (cpu, "range" if case[6] else "horizontal", sb, db, plane, "tail" if i >= width else "active")
                        if key not in mismatches:
                            t = "<h" if unit == 2 else "<i"
                            mismatches[key] = f"{case}; taps={taps}, output[{i}]={struct.unpack_from(t,left,i*unit)[0]} / {struct.unpack_from(t,right,i*unit)[0]}"
            finally:
                for proc in pair:
                    proc.stdin.close()
            for proc in pair:
                if proc.wait():
                    raise RuntimeError(f"{proc.args} exited {proc.returncode}")
    if mismatches:
        raise ValueError("\n".join(f"{key}: {spec}" for key, spec in mismatches.items()))
    return {"cpu_dispatch": cpus, **counts}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    p.add_argument("--cpu", action="append")
    a = p.parse_args()
    with TemporaryDirectory(prefix="vive-sws-rows-") as temp:
        pair = []
        for name, build, link in (("stock", a.stock, None), ("vive", a.vive, a.link)):
            exe = Path(temp) / name
            probe(build.resolve(), exe, a.cc, link, source=HERE / "row_probe.c")
            pair.append(exe)
        result = compare(*pair, a.cpu or policies())
        if platform.machine() == "loongarch64" and "lsx" in result["cpu_dispatch"]:
            for taps in (4, 8):
                guard = [subprocess.run([exe, f"guard-lsx-{taps}"]).returncode for exe in pair]
                if guard != [77, 0]:
                    raise ValueError(f"LSX {taps}-tap filter guard returned {guard}")
                result[f"lsx_filter_guard_{taps}"] = guard
        print(json.dumps(result, indent=2))
