"""Compare pinned stock and Vive registered CPU transpose graphs and FFmpeg commands."""
import argparse
import json
import os
from pathlib import Path
import platform
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upstream"))
from y4m_build import ffmpeg_link
from reference import RELEASE, REVISION

# Each plane has horizontal/vertical subsampling and a byte width per pixel.
FORMATS = {
    "gray": ((1, 1, 1),), "gray16be": ((1, 1, 2),), "rgb24": ((1, 1, 3),),
    "rgba": ((1, 1, 4),), "rgb48le": ((1, 1, 6),), "rgba64be": ((1, 1, 8),),
    "yuv420p": ((1, 1, 1), (2, 2, 1), (2, 2, 1)),
    "yuva420p10le": ((1, 1, 2), (2, 2, 2), (2, 2, 2), (1, 1, 2)),
    "gbrap16le": ((1, 1, 2),) * 4,
    "nv12": ((1, 1, 1), (2, 2, 2)), "p010le": ((1, 1, 2), (2, 2, 4)),
}
WIDE_FORMATS = {name + endian: ((1, 1, step),) for name, step in
                (("rgbf32", 12), ("rgb96", 12), ("rgbaf32", 16), ("rgba128", 16))
                for endian in ("le", "be")}
FATE = ("fate-filter-transpose", "fate-filter-pixfmts-transpose")


def fixture(fmt, width, height, direction, passthrough):
    if direction >= 4:  # FFmpeg's legacy spelling selects landscape passthrough.
        direction, passthrough = direction - 4, "landscape"
    skip = (passthrough == "landscape" and width >= height or
            passthrough == "portrait" and width <= height)
    src, dst = bytearray(), bytearray()
    planes = FORMATS.get(fmt) or WIDE_FORMATS[fmt]
    for p, (dx, dy, step) in enumerate(planes):
        w, h = (width+dx-1)//dx, (height+dy-1)//dy
        plane = bytearray()
        for y in range(h):
            for x in range(w):
                sample = p*71 + x*29 + y*113 + x*y*5
                if fmt in ("p010le", "yuva420p10le"):
                    for pair in range(step//2):
                        lane = (sample + pair*337) % 1024
                        plane += (lane << (6 if fmt == "p010le" else 0)).to_bytes(2, "little")
                elif fmt in WIDE_FORMATS:
                    bits = (0, 0x80000000, 1, 0x3f800000, 0x7f800000, 0xff800000, 0x7fc34567, 0x7f8abcde)
                    for c in range(step//4):
                        idx = (y*w+x)*(step//4)+c
                        lane = bits[idx] if idx < len(bits) else (sample*900001 + c*377119) & 0xffffffff
                        plane += lane.to_bytes(4, "little" if fmt.endswith("le") else "big")
                else:
                    plane.extend((sample + c*157) & 255 for c in range(step))
        src.extend(plane)
        if skip:
            dst.extend(plane)
            continue
        for oy in range(w):
            for ox in range(h):
                # Invert the four geometric transforms in display coordinates.
                sx, sy = ((oy, ox), (oy, h-1-ox), (w-1-oy, ox), (w-1-oy, h-1-ox))[direction]
                start = (sy*w + sx)*step
                dst.extend(plane[start:start+step])
    return bytes(src), bytes(dst), skip


def cases():
    for fmt in FORMATS:
        for direction in range(4):
            yield fmt, 19, 17, direction, "none", (1, 4)[direction % 2], direction, (3, 2)
    # Deliberately cross tile, slice and chroma boundaries. Re-run the same
    # signed-stride graph at 1 and 4 threads, including empty chroma slices.
    for w, h in ((1, 1), (3, 9), (7, 8), (8, 8), (9, 17), (32, 16), (33, 25)):
        for threads in (1, 4):
            yield "yuva420p10le", w, h, 3, "none", threads, 3, (0, 1)
    for w, h in ((13, 7), (7, 13), (11, 11)):
        for mode in ("landscape", "portrait"):
            yield "nv12", w, h, 1, mode, 4, 3, (5, 3)
    for fmt in ("yuv420p", "yuva420p10le", "nv12", "p010le"):
        yield fmt, 13, 21, 2, "none", 4, 13, (7, 4)  # alternating signs across planes
    for direction in range(4, 8):
        for w, h in ((13, 7), (7, 13)):
            yield "rgb24", w, h, direction, "none", 4, 1, (7, 4)


def build_client(build, work, name):
    link = [arg for arg in ffmpeg_link(build) if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    obj, exe = work / (name + ".o"), work / name
    subprocess.run([link[0], "-O2", "-std=c11", "-I", build, "-I", build/"src",
                    "-c", HERE/"graph.c", "-o", obj], check=True)
    i = link.index("ffmpeg_g")
    link[i:i+1] = [str(exe), str(obj)]
    subprocess.run(link, cwd=build, check=True)
    return exe


def run_case(build, graph, case):
    fmt, w, h, direction, mode, threads, sign, sar = case
    src, want, skip = fixture(fmt, w, h, direction, mode)
    result = subprocess.run([graph, fmt, str(w), str(h), str(direction), mode, str(threads),
                             str(sign), *map(str, sar)], input=src, capture_output=True)
    assert result.returncode == 0 and result.stdout == want, (case, "graph", result.stderr, len(result.stdout))
    meta, = [line.split()[1:] for line in result.stderr.splitlines() if line.startswith(b"TRANSPOSE ")]
    dims = (w, h) if skip else (h, w)
    aspect = sar if skip or not sar[0] else sar[::-1]
    planes = len(FORMATS.get(fmt) or WIDE_FORMATS[fmt])
    def negative_mask(base_bit, alternate_bit):
        return sum((bool(sign & base_bit) ^ bool(sign & alternate_bit and p % 2)) << p for p in range(planes))
    src_mask, dst_mask = negative_mask(1, 4), negative_mask(2, 8)
    jobs = 0 if skip else min(threads, dims[1])
    expected = [*dims, *aspect, *dims, *aspect, int(skip), int(not skip), src_mask if skip else dst_mask,
                threads, jobs]
    assert list(map(int, meta)) == expected, (case, expected, meta)
    proc = subprocess.run([build/"ffmpeg", "-nostdin", "-v", "error", "-filter_threads", str(threads),
                          "-noauto_conversion_filters", "-threads", "1", "-f", "rawvideo", "-pixel_format", fmt,
                          "-video_size", f"{w}x{h}", "-i", "pipe:0", "-vf",
                          f"transpose=dir={direction}:passthrough={mode}", "-frames:v", "1",
                          "-c:v", "rawvideo", "-threads:v", "1", "-pix_fmt", fmt, "-f", "rawvideo", "pipe:1"],
                          input=src, capture_output=True)
    assert proc.returncode == 0 and proc.stdout == want, (case, "CLI", proc.stderr, len(proc.stdout))
    return {"format": fmt, "input": [w, h], "output": dims, "dir": direction, "passthrough": mode,
            "threads": threads, "negative_input_planes": src_mask, "negative_sink_planes": dst_mask,
            "input_sar": sar, "output_sar": aspect, "shared_input": skip, "slice_jobs": jobs,
            "visible_bytes": len(want)}


def negotiated_refusals(graph):
    reasons = {}
    for fmt in ("yuv422p", "yuv440p", "pal8", "monow"):
        proc = subprocess.run([graph, fmt, "9", "7", "1", "none", "1", "0", "3", "2"],
                              input=b"", capture_output=True)
        assert proc.returncode != 0 and not proc.stdout and b"common format" in proc.stderr, (fmt, proc.stderr)
        reasons[fmt] = "no common format with implicit conversion disabled"
    return reasons


def configuration(build):
    version = subprocess.check_output([build / "ffmpeg", "-version"], text=True)
    assert version.startswith(f"ffmpeg version {RELEASE} ")
    flags = shlex.split(next(line.removeprefix("configuration: ") for line in version.splitlines()
                             if line.startswith("configuration: ")))
    nm = subprocess.check_output(["nm", "-u", build/"libavfilter/vf_transpose.o"], text=True)
    refs = sorted({line.split()[-1].lstrip("_") for line in nm.splitlines() if line.split()
                   and line.split()[-1].lstrip("_").startswith("vive_")})
    return flags, refs


def fate(build, checked):
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str((build/"src").resolve().parent))
    make = ["make", "-j4"]
    if checked:
        make += ["-f", "Makefile", "-f", str(HERE/"checked-library.mk")]
    subprocess.run([*make, *FATE, "KEEP_FILES=1"], cwd=build, env=env, check=True)
    results = {}
    for target in FATE:
        name = target.removeprefix("fate-")
        report = (build / "tests/data/fate" / (name + ".rep")).read_text().strip()
        assert report.startswith(name + ":0:"), report
        results[target] = report
    return results


def write_report(path, report):
    paired = report.pop("cases")
    wide = report.pop("candidate_only_cases")
    columns = list(paired[0])
    report["case_columns"] = columns
    report["negative_plane_masks"] = "Bit p indicates a negative linesize for plane p."
    report["matched_cases"] = {"count": len(paired), "formats": len(FORMATS),
                               "visible_bytes_per_executable_path": sum(r["visible_bytes"] for r in paired)}
    report["candidate_only"] = {
        "scope": "Supplemental 12- and 16-byte packed pixels. Only the candidate's registered graph and FFmpeg CLI "
                 "ran for these rows. Each matched the independent pixel oracle. Stock behavior is recorded separately.",
        "count": len(wide), "formats": len(WIDE_FORMATS),
        "visible_bytes_per_executable_path": sum(r["visible_bytes"] for r in wide)}
    # Keep one typed row per line so the portable evidence can be read or diffed.
    text = json.dumps(report, indent=2)[:-2]
    for field, records in (("cases", paired), ("candidate_only_cases", wide)):
        rows = (json.dumps([record[c] for c in columns]) for record in records)
        text += f',\n  "{field}": [\n    ' + ",\n    ".join(rows) + "\n  ]"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text + "\n}\n")
    print(f"{len(paired)} stock/candidate and {len(wide)} candidate-only graph and CLI cases matched the scalar oracle.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "candidate", "work", "report"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    report = {"ffmpeg_release": RELEASE, "ffmpeg_revision": REVISION, "host": platform.platform(),
              "builds": {}, "planes": FORMATS, "candidate_only_planes": WIDE_FORMATS,
              "graph_checks": ["exact visible plane bytes", "unchanged retained input and output padding",
                               "output AVFrame and link dimensions and SAR", "PTS, duration, range and frame tag",
                               "passthrough input backing identity", "observed jobs forwarded to FFmpeg executor"]}
    for name, directory in (("stock", args.stock), ("candidate", args.candidate)):
        build = directory.resolve()
        flags, refs = configuration(build)
        assert refs == ([] if name == "stock" else ["vive_transpose_slice"]), (name, refs)
        graph = build_client(build, work, name + "-graph")
        records = [run_case(build, graph, case) for case in cases()]
        if name == "stock":
            report["cases"] = records
            common_flags = flags
        else:
            assert records == report["cases"]
            extra = flags[len(common_flags):]
            assert flags[:len(common_flags)] == common_flags and len(extra) == 3, flags
            assert (extra[0] == "--enable-libvive-transpose" and extra[1].startswith("--extra-cflags=-I")
                    and extra[2].startswith("--extra-ldflags=-L")), extra
            # n8.1.1 declares these formats negotiable but does not install a
            # 12- or 16-byte vtable. These are independent-oracle cases only.
            report["candidate_only_cases"] = [run_case(build, graph, (fmt, 19, 17, d, "none",
                                               (1, 4)[d % 2], d, (3, 2)))
                                              for fmt in WIDE_FORMATS for d in range(4)]
        portable = [flag.replace(str(HERE.parent.parent.parent), "$VIVE_ROOT") for flag in flags]
        report["builds"][name] = {"configuration": portable, "vf_transpose_object_imports": refs,
                                  "registered_graph_cases": len(records), "ffmpeg_cli_cases": len(records),
                                  "negotiation_refusals": negotiated_refusals(graph), "fate": fate(build, name=="candidate")}
    write_report(args.report, report)


if __name__ == "__main__":
    main()
