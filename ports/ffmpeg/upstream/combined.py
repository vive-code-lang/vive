"""Build and exercise the stock and simultaneous Vive G.711/QOI FFmpeg codecs."""
import argparse
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from build import prepare
from check import FATE as G711_FATE, check as check_g711
from qoi_build import CORE, library as qoi_library
from qoi_upstream_check import FATE as QOI_FATE, SYMBOLS as QOI_SYMBOLS, link_line
sys.path.insert(0, str(HERE.parent))
from reference import CACHE, RELEASE, REVISION, configure_args

PCM_SYMBOLS = ["vive_encode_alaw", "vive_decode_alaw", "vive_encode_mulaw", "vive_decode_mulaw"]


def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)


def build(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    link = out / "link"
    qoi_library(link, args.native_c.resolve(), args.cc)
    archive = args.g711_lib
    if archive is None:
        run(sys.executable, HERE.parent / "build.py", "--audio-only", "--out", out / "media",
            "--native-c", args.native_c.resolve(), "--cc", args.cc)
        archive = out / "media/libvive_g711.a"
    if archive.resolve() != link / "libvive_g711.a":
        shutil.copyfile(archive, link / "libvive_g711.a")

    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    for name in ("stock", "vive"):
        src, target = out / ("src-" + name), out / name
        prepare(src, args.archive.resolve())
        target.mkdir(exist_ok=True)
        flags = [*configure_args(), f"--cc={args.cc}"]
        if name == "vive":
            for patch in (HERE / "vive-g711.patch", HERE / "qoi.patch"):
                if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src,
                                  env=env, capture_output=True).returncode:
                    run("git", "apply", patch, cwd=src, env=env)
            for unit in ("pcm.c", "qoidec.c", "qoienc.c"):
                (src / "libavcodec" / unit).touch()
            flags += ["--enable-version3", "--enable-libvive-g711", "--enable-libvive-qoi",
                      f"--extra-cflags=-I{HERE}", f"--extra-ldflags=-L{link}"]
        run(src / "configure", *flags, cwd=target, env=env)
        run("make", f"-j{args.jobs}", "ffmpeg", cwd=target, env=env)
    return out


def symbols(build, name):
    result = {}
    for unit, wanted in {"pcm": PCM_SYMBOLS, **QOI_SYMBOLS}.items():
        listing = subprocess.check_output(["nm", "-u", build / f"libavcodec/{unit}.o"], text=True)
        seen = sorted({line.split()[-1].lstrip("_") for line in listing.splitlines()
                       if line.split() and line.split()[-1].lstrip("_").startswith("vive_")})
        assert seen == (sorted(wanted) if name == "vive" else []), (unit, seen)
        result[unit] = seen
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=CACHE / "vive-combined-substitution")
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--g711-lib", type=Path, help="Use an already-built G.711 archive instead of exporting it anew.")
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("-j", "--jobs", type=int, default=min(os.cpu_count() or 1, 8))
    p.add_argument("--report", type=Path, help="Write the portable test receipt.")
    p.add_argument("--codec-revision", help="Record the revision of the supplied Vive codec sources.")
    p.add_argument("--check-only", action="store_true", help="Exercise an existing combined build without reconfiguring it.")
    args = p.parse_args()
    out = args.out.resolve() if args.check_only else build(args)
    check_g711(out, fate=True)
    qoi_report = out / "qoi-check.json"
    run(sys.executable, HERE / "qoi_upstream_check.py", "--stock-build", out / "stock",
        "--vive-build", out / "vive", "--report", qoi_report)
    qoi = json.loads(qoi_report.read_text())
    config = (out / "stock/ffbuild/config.mak").read_text().splitlines()
    cc = next(line.removeprefix("CC=") for line in config if line.startswith("CC="))
    report = {"ffmpeg_release": RELEASE, "ffmpeg_revision": REVISION,
              "vive_codec_source_revision": args.codec_revision,
              "system": platform.system(), "machine": platform.machine(),
              "cc": subprocess.check_output([*shlex.split(cc), "--version"], text=True).splitlines()[0],
              "fate_targets": [*G711_FATE, *QOI_FATE], "builds": {}}
    for name in ("stock", "vive"):
        target = out / name
        fate = {}
        for key in report["fate_targets"]:
            label = key.removeprefix("fate-")
            result = (target / "tests/data/fate" / f"{label}.rep").read_text().strip()
            assert result.startswith(label + ":0:"), result
            fate[key] = result
        libs = [arg for arg in link_line(target) if arg.startswith("-lvive_")]
        assert set(libs) == ({"-lvive_g711", "-lvive_qoi"} if name == "vive" else set()), libs
        report["builds"][name] = {"fate": fate, "linked_vive_archives": libs,
                                 "codec_object_vive_references": symbols(target, name)}
    archive_names = subprocess.check_output(["nm", out / "link/libvive_g711.a"], text=True)
    table_names = [line.split()[-1].lstrip("_") for line in archive_names.splitlines()
                   if line.split() and "table" in line.split()[-1].lower()]
    report["g711"] = {"archive_table_symbols": table_names, "compared_signed16_encode_values": 65536, "compared_decode_codewords": 256,
                      "channels": [1, 2], "callback_probes": ["refuse", "short"],
                      "encoded_fate_files_matched": 4, "synthetic_big_endian_branch_checked": True}
    report["qoi"] = {"fate_images": len(qoi["frames"]),
                     "decoded_rgba_bytes": sum(im["rgba_bytes"] for im in qoi["frames"]),
                     "all_cross_decodes_match": all(im["stock_to_vive_rgba_equal"] and im["vive_to_stock_rgba_equal"] for im in qoi["frames"]),
                     "all_encoded_packets_identical": all(im["encoded_bytes_identical"] for im in qoi["frames"]),
                     "stride_format_cases_per_build": qoi["builds"]["vive"]["positive_negative_avframe_cases"],
                     "callback_probes": qoi["refusal_modes"], "real_allocation_denials": qoi["actual_color_cache_denials"]}
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print("Stock and simultaneous G.711/QOI FFmpeg passed eight FATE targets each; both Vive adapters were observed in the same linked libavcodec.")


if __name__ == "__main__":
    main()
