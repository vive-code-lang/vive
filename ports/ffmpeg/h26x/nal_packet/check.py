"""Compare FFmpeg's common packet lifecycle with the Surface implementation."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h264_nal_check import pcm_fixture
from qoi_upstream_check import link_line


def fate(source, directory, program, samples):
    cases = (
        ("h264-conformance-aud_mw_e", ["-i", samples / "h264-conformance/AUD_MW_E.264"]),
        ("hevc-conformance-AMP_A_Samsung_4",
         ["-flags", "output_corrupt", "-i", samples / "hevc-conformance/AMP_A_Samsung_4.bit"]),
        ("vvc-output-ref", ["-c:v", "vvc", "-i", samples / "vvc/Hierarchical.bit"]),
    )
    reports = directory / "tests/data/fate"
    reports.mkdir(parents=True)
    for name, args in cases:
        run = shlex.join(["framecrc", *map(str, args)])
        subprocess.run([source / "tests/fate-run.sh", "fate-" + name, samples, "",
                        program.parent, run], cwd=directory, check=True)
        report = (reports / (name + ".rep")).read_text().split(":")
        if report[:2] != [name, "0"]:
            raise ValueError(f"incomplete FATE result for {name}")


def check(build, archive, payload, headers, clips, cc, samples=None):
    stock = (build / "src").resolve()
    relative = Path("libavcodec/h2645_parse.c")
    providers = []
    if payload:
        providers.append((PORT / "upstream/h264_nal.patch", "LIBVIVE_NAL", payload))
    if headers:
        providers.append((HERE.parent / "nal_headers/ffmpeg.patch", "LIBVIVE_NAL_HEADERS", headers))
    providers.append((HERE / "ffmpeg.patch", "LIBVIVE_NAL_PACKET", archive))
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        source = tmp / relative
        source.parent.mkdir()
        source.write_bytes((stock / relative).read_bytes())
        common = [cc, "-std=c11", "-O2", "-I", build, "-I", stock, "-I", stock / "libavcodec"]
        candidate = common.copy()
        libraries = []
        for patch, macro, library in providers:
            subprocess.run(["git", "apply", "--include=" + str(relative), patch], cwd=tmp,
                           env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tmp.parent)}, check=True)
            candidate += ["-DCONFIG_" + macro + "=1", "-I", patch.parent, "-I", library.parent]
            libraries.append(library)
        unit = tmp / "h2645_parse.o"
        subprocess.run([*candidate, "-c", source, "-o", unit], check=True)
        imports = set(subprocess.check_output(["nm", "-u", unit], text=True).split())
        for name in ("h26x_packet_split", "h26x_packet_close", "h26x_rbsp_capacity", "h26x_rbsp_refresh"):
            if not ({"_vive_" + name, "vive_" + name} & imports):
                raise ValueError(f"missing registered Surface entry point {name}")
        observations = []
        for label, obj, archives in (("stock", stock / relative, []), ("vive", unit, libraries)):
            exe = tmp / (label + "-probe")
            subprocess.run([*common, HERE / "probe.c", obj, *archives,
                            build / "libavutil/libavutil.a", "-lpthread", "-lm", "-o", exe], check=True)
            streams = [samples / "lcevc" / name for name in ("8bit_2D.lcevc", "8bit_2D_vui.lcevc")] if samples else []
            observations.append(subprocess.check_output([exe, *streams]))
        if observations[0] != observations[1]:
            old, new = [out.splitlines() for out in observations]
            at = next((i for i, (a, b) in enumerate(zip(old, new)) if a != b), min(len(old), len(new)))
            raise ValueError(f"packet observation {at}: stock={old[at:at+1]}, Surface={new[at:at+1]}")
        print("5120 packet calls, 80 double closes and two allocation failures with recovery match")
        exe = tmp / "ffmpeg"
        command = link_line(build)
        command[1:1] = [unit]
        command[command.index("-o") + 1] = exe
        subprocess.run([*command, *libraries], cwd=build, check=True)
        if samples:
            fate(stock, tmp / "stock-fate", build / "ffmpeg", samples)
            fate(stock, tmp / "checked-fate", exe, samples)
            print("three upstream decoder FATE references and two LCEVC packet streams match")
        avc = tmp / "ipcm.h264"
        avc.write_bytes(pcm_fixture()[0])
        for clip in [avc, *clips]:
            opts = ["-v", "error", "-xerror", "-threads", "1", "-i", clip,
                    "-map", "0:v:0", "-fps_mode", "passthrough", "-f", "framecrc", "-"]
            a, b = [subprocess.check_output([program, *opts]) for program in (build / "ffmpeg", exe)]
            frames = sum(line.startswith(b"0,") for line in a.splitlines())
            if a != b or frames == 0:
                raise ValueError(f"decoded frames differ for {clip}")
            print(f"{clip.name}: {frames} frames match")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("library", type=Path)
    parser.add_argument("clips", type=Path, nargs="*")
    parser.add_argument("--payload-library", type=Path)
    parser.add_argument("--header-library", type=Path)
    parser.add_argument("--fate-samples", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    check(args.stock_build.resolve(), args.library.resolve(),
          args.payload_library and args.payload_library.resolve(),
          args.header_library and args.header_library.resolve(),
          [p.resolve() for p in args.clips], args.cc,
          args.fate_samples and args.fate_samples.resolve())
