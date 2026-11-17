"""Compare actual libswscale output callbacks and public scaling results against stock."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe
from swscale.frame_checks import matching_frames, record, visible_pixels
from contextlib import ExitStack


def records(raw):
    at = 0
    while at < len(raw):
        head = struct.unpack_from("=6I", raw, at)
        at += 24
        yield head[:-1], raw[at:at + head[-1]]
        at += head[-1]


def public_cases(formats):
    for dst in formats:
        for src in ("yuv444p", "yuva444p16le", "rgba"):
            for w, h, dw, dh, si, di, split, flags in (
                (33, 14, 23, 9, 0, 0, 0, 4), (17, 8, 27, 15, 5, 10, 4, 2),
                (65, 19, 72, 21, 0, 15, 0, 4 | 8192), (13, 7, 32, 18, 0, 0, 0, 16),
            ):
                yield src, dst, w, h, si, di, 64, split, 0, dw, dh, flags

    for bits in (9, 10, 12, 14):
        for endian in ("le", "be"):
            dst = f"yuv420p{bits}{endian}"
            if dst in formats:
                for width in (17, 23, 24, 25, 31):
                    yield "yuv420p", dst, 16, 9, 0, 0, 32, 0, 0, width, 13, 4


def context_cases(names):
    destinations = ("rgb565le", "bgr555be", "rgb444le", "rgb8", "bgr8", "rgb4", "bgr4_byte",
                    "monob", "monow", "rgba", "rgba64be", "gbrap12le", "gbrapf32le", "ayuv64be",
                    "yuyv422", "ya8", "nv12", "p010le", "nv24", "grayf32be")
    for dst in destinations:
        if dst not in names:
            continue
        for src in ("yuva444p16le", "yuv420p"):
            for dither in range(6):
                for flags, matrix, api, reverse, threads in ((4, 1, 0, 0, 1), (4 | 8192, 5, 0, 1, 1),
                                                             (2, 5, 1, 0, 1), (16 | 8192, 1, 1, 1, 1),
                                                             (2, 5, 1, 0, 4)):
                    yield src, dst, flags, dither, matrix, api, reverse, threads


def edge_record(process, case):
    frame = record(process, case)
    planes = process.stdout.read(1)
    if len(planes) != 1:
        raise RuntimeError(f"missing destination planes for {case}")
    return frame, process.stdout.read(128 * planes[0])


def compare_edges(programs):
    formats = ("gray", "gray16le", "yuv420p", "nv12", "yuyv422", "rgb565le", "rgba", "rgb48le",
               "gbrp", "gbrap12le", "gbrpf32le", "rgb4", "monob")
    count = 0
    for cpu in ("0", "1"):
        with ExitStack() as stack:
            stock, checked = [stack.enter_context(subprocess.Popen([exe, cpu], stdin=subprocess.PIPE,
                                                                   stdout=subprocess.PIPE)) for exe in programs]
            try:
                for fmt in formats:
                    for width in (17, 23, 65):
                        for reverse in (0, 1):
                            key = fmt, reverse, width
                            ref, _ = edge_record(stock, (*key, 1))
                            backed, _ = edge_record(checked, (*key, 1))
                            raw, guards = edge_record(checked, (*key, 0))
                            if struct.unpack_from("=ii", ref) != (19, 19) or backed != ref:
                                raise ValueError(f"frame-backed row edges differ for {key}, CPU {cpu}")
                            if raw[:8] != ref[:8] or visible_pixels(raw) != visible_pixels(ref):
                                raise ValueError(f"raw pixels differ for {key}, CPU {cpu}")
                            # Each tight plane has 64 initialized bytes before and after its
                            # visible rows. The row writer may borrow them only with an AVFrame.
                            if not guards or any(byte != 0xd9 for byte in guards):
                                raise ValueError(f"raw writer crossed {key} plane, CPU {cpu}")
                            count += 1
            finally:
                stock.stdin.close()
                checked.stdin.close()
            if stock.wait() or checked.wait():
                raise ValueError("edge probe failed")
    return count


def run(stock, candidate, link, cc, work, planes_only):
    direct, names, public, contexts, edges = [], [], [], [], []
    for build, prefix, lib in ((stock, "stock", None), (candidate, "surface", link)):
        rows = work / (prefix + "-rows")
        probe(build, rows, cc, lib, source=HERE / "probe.c")
        direct.append(subprocess.check_output([rows]))
        names.append(subprocess.check_output([rows, "--planes" if planes_only else "--outputs"], text=True).splitlines())
        exe = work / (prefix + "-public")
        probe(build, exe, cc, lib)
        public.append(exe)
        context = work / (prefix + "-context")
        probe(build, context, cc, lib, source=HERE / "context_probe.c")
        contexts.append(context)
        edge = work / (prefix + "-edges")
        probe(build, edge, cc, lib, source=HERE / "edge_probe.c")
        edges.append(edge)
    if names[0] != names[1]:
        raise ValueError("available output formats differ")
    row_count, frame_count = 0, 0
    for a, b in zip(records(direct[0]), records(direct[1]), strict=True):
        if a[0] != b[0]:
            raise ValueError(f"callback selections differ: {a[0]}, {b[0]}")
        if a[1] != b[1]:
            at = next(i for i, (x, y) in enumerate(zip(a[1], b[1])) if x != y)
            raise ValueError(f"callback {a[0]}, byte {at}: stock {a[1][at]}, Vive {b[1][at]}")
        row_count += 1
    cases = list(public_cases(names[0]))
    request = "".join(" ".join(map(str, spec)) + "\n" for spec in cases).encode()
    for cpu in ("0", "1"):
        blobs = [subprocess.check_output([exe, cpu, "backed"], input=request) for exe in public]
        off = 0
        for case in cases:
            n, = struct.unpack_from("=Q", blobs[0], off)
            m, = struct.unpack_from("=Q", blobs[1], off)
            off += 8
            if n != m:
                raise ValueError(f"{case}, record sizes {n} and {m}")
            if not n:
                raise ValueError(f"stock refused {case}")
            a, b = (raw[off:off + n] for raw in blobs)
            count = struct.unpack_from("=ii" if case[7] else "=i", a)
            if min(count) < 0 or sum(count) != case[10]:
                raise ValueError(f"stock public rows {count} on {case}")
            if a != b:
                at = next(i for i, (x, y) in enumerate(zip(a, b)) if x != y)
                raise ValueError(f"{case}, CPU {cpu}, byte {at}: stock {a[at]}, Vive {b[at]}")
            off += n
            frame_count += 1
        if any(off != len(raw) for raw in blobs):
            raise ValueError("unexpected trailing public frame data")
    accepted = refused = 0
    for _, _, record in matching_frames(*contexts, lambda: context_cases(names[0]), accepts_refusal=lambda _: True):
        if min(struct.unpack_from("=ii", record)) < 0:
            refused += 1
        else:
            accepted += 1
    return {"tight_destination_pairs": compare_edges(edges), "callback_rows": row_count, "public_frames": frame_count, "reused_contexts": accepted,
            "matching_context_refusals": refused,
            "public_output_formats": len(names[0]), "cpu": ["scalar", "native"]}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    p.add_argument("--link", type=Path, required=True)
    p.add_argument("--cc", default="clang")
    p.add_argument("--planes-only", action="store_true", help="restrict public cases to extended planar storage")
    args = p.parse_args()
    with TemporaryDirectory(prefix="vive-output-") as tmp:
        print(json.dumps(run(args.stock.resolve(), args.vive.resolve(), args.link.resolve(), args.cc,
                             Path(tmp), args.planes_only), indent=2))
