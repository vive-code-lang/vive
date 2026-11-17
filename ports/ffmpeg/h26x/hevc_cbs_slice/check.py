"""Compare HEVC slice syntax at bit boundaries and through the registered FFmpeg filters."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.hevc_cbs_slice.build import ROOTS
from h26x.cbs.check import remux
from qoi_upstream_check import link_line


def probe(build, directory, cc, overlay=None):
    obj, exe = directory / "probe.o", directory / "probe"
    config = (build / "ffbuild/config.mak").read_text().splitlines()
    cflags = shlex.split(next(s.removeprefix("CFLAGS=") for s in config if s.startswith("CFLAGS=")))
    includes = [arg for arg in cflags if arg.startswith("-I")]
    source = (build / "src").resolve()
    search = ["-I", overlay] if overlay else []
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", *search, "-I", build, "-I", source,
                    "-I", source / "libavcodec", *includes,
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [item for item in link_line(build) if not item.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def pictures(build, bitstream):
    data = subprocess.check_output([build / "ffmpeg", "-v", "error", "-flags", "output_corrupt", "-f", "hevc",
                                    "-i", "pipe:0", "-c:v", "rawvideo", "-f", "framecrc", "pipe:1"], input=bitstream)
    return [row for row in data.splitlines() if not row.startswith(b"#")]


def all_streams(stock, checked, samples):
    accepted = diagnosed = rejected = size = 0
    for sample in sorted((samples / "hevc-conformance").glob("*.bit")):
        args = ["-nostdin", "-v", "error", "-f", "hevc", "-i", sample, "-c:v", "copy",
                "-bsf:v", "hevc_metadata=aud=insert:sample_aspect_ratio=4/3", "-f", "hevc", "pipe:1"]
        a, b = [subprocess.run([build / "ffmpeg", *args], capture_output=True) for build in (stock, checked)]
        if a.returncode != b.returncode or a.stdout != b.stdout:
            raise ValueError(f"{sample.name} rewrite differs: {a.returncode}/{b.returncode}, {len(a.stdout)}/{len(b.stdout)} bytes")
        if a.returncode == 0:
            accepted += 1
            diagnosed += bool(a.stderr)
        else:
            rejected += 1
            print(f"{sample.name}: both returned {a.returncode}")
        size += len(a.stdout)
    print(f"HEVC conformance corpus: {accepted} exit 0 ({diagnosed} with stock diagnostics), "
          f"{rejected} matching refusals, {size} matching output bytes")


def check(stock, checked, samples, cc, full_corpus, rewrite_reference=None):
    roots = {"vive_" + name for name in ROOTS}
    for build, expected in ((stock, set()), (checked, roots)):
        names = subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h265.o"], text=True).split()
        if {n.lstrip("_") for n in names} & roots != expected:
            raise ValueError(f"unexpected slice provider in {build}")
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp)
        observations, widths = [], []
        for build in (stock, checked):
            exe = probe(build, scratch, cc)
            observations.append(subprocess.check_output([exe]))
            widths.append(subprocess.check_output([exe, "widths"]))
        a, b = observations
        if not a or a != b:
            i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            raise ValueError(f"cursor, trace or slice state differs at byte {i}: {a[i:i+50]!r} != {b[i:i+50]!r}")
        print(f"{len(a)} trace, status, raw slice and bounded cursor observation bytes match")
        original = (b"poc_lsb_lt[i] 9 256 0 0\nslice_segment_address 17 65542 6 0\n"
                    b"chroma_offset_l0[i][j] 33 65535 -1 0\nchroma_offset_l1[i][j] 33 -60000 5536 0\n")
        fixed = (b"poc_lsb_lt[i] 9 256 256 1\nslice_segment_address 17 65542 65542 1\n"
                 b"chroma_offset_l0[i][j] 33 65535 65535 1\nchroma_offset_l1[i][j] 33 -60000 -60000 1\n")
        overlay = scratch / "corrected-native"
        (overlay / "libavcodec").mkdir(parents=True)
        for name in ("cbs_h265.c", "cbs_h265.h", "cbs_h265_syntax_template.c"):
            shutil.copyfile(stock / "src/libavcodec" / name, overlay / "libavcodec" / name)
        subprocess.run(["git", "apply", HERE / "native-field-width.patch"], cwd=overlay,
                       env={**os.environ, "GIT_CEILING_DIRECTORIES": str(scratch)}, check=True)
        native = probe(stock, scratch, cc, overlay)
        if widths != [original, fixed] or subprocess.check_output([native, "widths"]) != fixed:
            raise ValueError(f"unexpected coded/stored values or roundtrip for wide fields: {widths!r}")
        print("9-bit POC, 17-bit segment address and two 16-bit-video chroma offsets roundtrip in both corrected builds")
        for name in ("DSLICE_A_HHI_5", "WP_A_MAIN10_Toshiba_3", "LTRPSPS_A_Qualcomm_1"):
            sample = samples / "hevc-conformance" / (name + ".bit")
            baseline, _ = remux(stock / "ffmpeg", "hevc", sample, None)
            rewritten = [remux(build / "ffmpeg", "hevc", sample, "hevc_metadata=aud=insert:sample_aspect_ratio=4/3")[0]
                         for build in (stock, checked)]
            if rewritten[0] == baseline or rewritten[0] != rewritten[1]:
                raise ValueError(f"{name} metadata rewrite differs")
            frames = pictures(stock, baseline)
            if not frames or pictures(checked, rewritten[1]) != frames:
                raise ValueError(f"{name} edited stream decodes to different frame records")
            traces = [remux(build / "ffmpeg", "hevc", sample, "trace_headers", trace=True)
                      for build in (stock, checked)]
            if traces[0] != traces[1] or not any(b"slice_type" in field for field in traces[0][1]):
                raise ValueError(f"{name} header trace differs")
            target = "hevc-conformance-" + name
            for mode, build in enumerate((stock, checked)):
                run = scratch / f"fate-{mode}"
                reports = run / "tests/data/fate"
                reports.mkdir(exist_ok=True, parents=True)
                cmd = shlex.join(["framecrc", "-flags", "output_corrupt", "-i", str(sample)])
                subprocess.run([stock / "src/tests/fate-run.sh", "fate-" + target, samples, "", build, cmd], cwd=run,
                               check=True)
                if (reports / (target + ".rep")).read_text().split(":")[:2] != [target, "0"]:
                    raise ValueError(f"incomplete {target} FATE record")
            print(f"{name}: {len(rewritten[0])} rewritten bytes, {len(traces[0][1])} header traces, "
                  f"{len(frames)} decoded edited frames and FATE pictures match")
    if full_corpus:
        all_streams(rewrite_reference or stock, checked, samples)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    cli.add_argument("--all-streams", action="store_true", help="rewrite every installed HEVC conformance vector")
    cli.add_argument("--rewrite-reference", type=Path, help="native FFmpeg with the same container and metadata fixes")
    a = cli.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc, a.all_streams,
          a.rewrite_reference.resolve() if a.rewrite_reference else None)
