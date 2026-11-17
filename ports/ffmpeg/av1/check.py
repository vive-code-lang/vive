"""Qualify AV1 frame timing, registered parser transitions and public media."""
import argparse
from pathlib import Path
import shlex
import re
import subprocess

HERE = Path(__file__).resolve().parent
SAMPLES = ("annexb.obu", "decode_model.ivf", "film_grain.ivf", "frames_refs_short_signaling.ivf",
           "non_uniform_tiling.ivf", "seq_hdr_op_param_info.ivf", "still_picture_rgb.obu", "switch_frame.ivf")


def client(build, work, source="check_parser.c"):
    output = work / (Path(source).stem + "-" + build.name)
    recipe = ("include ffbuild/config.mak\nclient:\n"
              f"\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -Isrc {shlex.quote(str(HERE / source))} "
              "$(LDFLAGS) libavformat/libavformat.a libavcodec/libavcodec.a libavutil/libavutil.a "
              "$(EXTRALIBS-avformat) $(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) $(EXTRALIBS) "
              f"-o {shlex.quote(str(output))}\n")
    subprocess.run(["make", "-sf", "-", "client"], input=recipe, text=True, cwd=build, check=True)
    return output


def match(programs, args):
    a, b = [subprocess.check_output([p, *args]) for p in programs]
    if a != b:
        where = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"{args}: first difference at byte {where}, sizes {len(a)}, {len(b)}")
    return a


def main(stock, vive, work, samples, accelerator, vectors):
    work.mkdir(exist_ok=True, parents=True)
    clients = [client(build, work) for build in (stock, vive)]
    if "CONFIG_LIBVIVE_AV1_DECODER 1" in (vive / "config.h").read_text():
        match([client(build, work, "check_frame.c") for build in (stock, vive)], [])
        print("Matched 4,096 derived frame/tile layouts and 128 display, metadata and flush histories.")
        levels = match([client(build, work, "check_levels.c") for build in (stock, vive)], [])
        print(f"Passed FFmpeg AV1 levels and matched {len(levels.splitlines())} descriptor/limit observations.")
    if "CONFIG_LIBVIVE_CBS_AV1 1" in (vive / "config.h").read_text():
        match([client(build, work, "cbs/check_fields.c") for build in (stock, vive)], [])
        print("Matched 40,960 CBS field reads/writes with traces and 4,096 mixed and damaged OBU fragments.")
        match([client(build, work, "cbs/check_writer.c") for build in (stock, vive)], [])
        print("Matched 840 OBU writer configurations, the public buffer-growth retry and empty assembly.")
    programs = [build / "ffmpeg" for build in (stock, vive)]
    rates = len(match(clients, []).splitlines())
    traces = media = pixels = pixel_streams = 0
    refusals = []
    fixtures = [samples / name for name in SAMPLES]
    if vectors:
        fixtures.extend(vectors / ("av1-1-" + name + ".ivf") for name in
                        ("b8-02-allintra", "b8-03-sizedown", "b8-03-sizeup", "b8-04-cdfupdate",
                         "b8-05-mv", "b8-06-mfmv", "b8-22-svc-L1T2", "b8-22-svc-L2T1", "b8-22-svc-L2T2",
                         "b8-23-film_grain-50", "b10-23-film_grain-50"))
    # The MP4 codec configuration supplies real extradata to the public parser.
    mp4 = work / "extradata.mp4"
    common = ["-hide_banner", "-loglevel", "error", "-nostdin"]
    subprocess.run([programs[0], *common, "-y", "-i", fixtures[1], "-map", "0:v:0", "-c", "copy", mp4], check=True)
    raw = work / "temporal.obu"
    subprocess.run([programs[0], *common, "-y", "-i", fixtures[1], "-c:v", "copy", "-f", "obu", raw], check=True)
    if "CONFIG_LIBVIVE_AV1_OBU 1" in (vive / "config.h").read_text():
        match([client(build, work, "check_format.c") for build in (stock, vive)], [raw])
        print("Matched AV1 configuration and packet filtering, including retained aliases, padding and partial output.")
    if "CONFIG_LIBVIVE_AV1_DEMUX 1" in (vive / "config.h").read_text():
        demux = [client(build, work, "demux/check_demux.c") for build in (stock, vive)]
        for name, path in (("av1", fixtures[0]), ("obu", raw)):
            match(demux, [name, path])
        print("Matched 72 registered demux histories with fragmented reads, I/O errors, truncation and seeks.")
    for src in [*fixtures, mp4]:
        traces += match(clients, [src]).count(b"packet ")
        media += len(match(programs, [*common, "-i", src, "-map", "0:v:0", "-c:v", "copy",
                                      "-f", "ivf", "pipe:1"]))
        if accelerator:
            flags = [*common, "-hwaccel", accelerator, "-c:v", "av1", "-i", src, "-map", "0:v:0",
                     "-an", "-threads:v", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
            a, b = [subprocess.run([p, *flags], capture_output=True) for p in programs]
            if a.returncode != b.returncode or a.stdout != b.stdout:
                raise ValueError(f"{src.name}: hardware decode differs")
            if a.returncode:
                if re.sub(rb"0x[0-9a-f]+", b"PTR", a.stderr) != re.sub(rb"0x[0-9a-f]+", b"PTR", b.stderr):
                    raise ValueError(f"{src.name}: hardware refusal diagnostics differ")
                refusals.append(f"{src.name} (exit {a.returncode})")
            else:
                if not a.stdout:
                    raise ValueError(f"{src.name}: no decoded frame")
                pixel_streams += 1
                pixels += len(a.stdout)
    print(f"Matched {rates} frame rates, {traces} public parser transitions, {media} remuxed bytes"
          + (f", and {pixels} decoded bytes in {pixel_streams} {accelerator} streams." if accelerator else "."))
    if refusals:
        print("Matching hardware refusals:", ", ".join(refusals))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work", "samples"):
        parser.add_argument("--"+name, type=Path, required=True)
    parser.add_argument("--vectors", type=Path, help="exercise all eleven FATE AV1 conformance vectors")
    parser.add_argument("--hwaccel", help="also compare complete decoded frames using this accelerator")
    args = parser.parse_args()
    main(args.stock.resolve(), args.vive.resolve(), args.work.resolve(), args.samples.resolve(), args.hwaccel, args.vectors)
