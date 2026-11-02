"""Count the registered LUT slice, with complete rawvideo frames checked against stock."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
from urllib.request import urlretrieve

from benchmarks.studies.ffmpeg.reservation_products import sdk
from benchmarks.toolchain_sources import issuer_lock
from marks import lut_calls, observe, roles
from sources import LUT, STREAM, inputs, issuer

GIT_ARCHIVE = "https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
CONFIG = ["--disable-autodetect", "--disable-doc", "--disable-debug", "--enable-version3",
          "--enable-zlib", "--enable-sdl2", "--enable-ffplay", "--enable-filter=ashowinfo"]
PROVIDER = """from pathlib import Path
import sys
root, output, native, runtime, cc, placement = sys.argv[1:]
sys.path.insert(0, root)
from avfilter.lut.build import library
library(Path(output), Path(native), cc, Path(runtime), local=placement == "local")
"""
STAGES = [("1", "map", "map"), ("2", "map", "map-trial"),
          ("3", "slice", "map-trial"), ("7", "slice", "extent")]
SHIPPING = [("before", "slice", "before"), ("after", "slice", "after")]
FORMATS = ["yuv420p", "yuv420p10le", "rgb24", "rgba64le"]


def stock_sdk(args):
    if args.stock_sdk:
        return args.stock_sdk
    archive = args.ffmpeg_archive or args.cache / "board-marked" / "ffmpeg-239f2c73.tar.gz"
    with issuer_lock(archive):
        if not archive.is_file():
            with TemporaryDirectory(dir=archive.parent) as tmp:
                downloaded = Path(tmp) / "archive"
                urlretrieve(GIT_ARCHIVE, downloaded)
                downloaded.replace(archive)
    _, build = sdk.configured(args.products / "stock", archive, args.cc, CONFIG, args.jobs)
    return build


def program(args, build, source, core, stage, placement):
    dest = args.products / "lut" / stage / placement
    binary = dest / "ffmpeg_g"
    with issuer_lock(dest):
        if not binary.is_file():
            dest.mkdir(exist_ok=True)
            provider = dest / "provider"
            subprocess.run([sys.executable, "-I", "-S", "-c", PROVIDER, source / "ports/ffmpeg",
                            provider, core / ".lake/build/bin/nativeC", core / "runtime", args.cc,
                            placement], check=True)
            members = sdk.registered_units(build, (build / "src").resolve(), dest, ["libavfilter/vf_lut"],
                                           [source / LUT / "ffmpeg.patch"],
                                           ["-I" + str(provider / "include"), "-I" + str(core / "runtime"),
                                            "-DCONFIG_LIBVIVE_LUT=1"])
            staged = dest / "ffmpeg_g.link"
            sdk.link_tool(build, "ffmpeg", staged, members, [provider / "libvive_lut.a"],
                          dest / "build.log", symbols=True)
            staged.replace(binary)
    return binary


def raw_input(stock, source, dest, pixel):
    target = dest / (pixel + ".input")
    with issuer_lock(target):
        if not target.is_file():
            staged = target.with_suffix(".partial")
            subprocess.run([stock, "-hide_banner", "-nostdin", "-loglevel", "error", "-threads", "1",
                            "-filter_threads", "1", "-f", "h264", "-i", source / STREAM, "-vf",
                            "scale=128:96:flags=bilinear", "-frames:v", "4", "-pix_fmt", pixel, "-c:v",
                            "rawvideo", "-threads", "1", "-f", "rawvideo", "-y", staged], check=True)
            staged.replace(target)
    return target


def run(args, originals):
    historical = STAGES if args.full else [STAGES[-1]]
    selected = roles(args.comparison, historical, SHIPPING)
    actors = {}
    for stage, source_name, compiler in selected:
        source, core = inputs(args, source_name, compiler), issuer(args, compiler)
        actors[stage] = (source, core)
    if args.stage_only:
        return [dict(stage=stage, source=str(source), core=str(core)) for stage, (source, core) in actors.items()]
    build = stock_sdk(args)
    stock = build / "ffmpeg_g"
    rows, stock_wires = [], {}
    for stage, (source, core) in actors.items():
        programs = {"stock": stock} if args.full or not stock_wires else {}
        placements = ("external", "local") if args.full or stage == "7" else ("local",)
        programs.update({place: program(args, build, source, core, stage, place) for place in placements})
        for pixel in FORMATS if args.full else ("rgb24",):
            raw = raw_input(stock, source, args.products / "lut-inputs", pixel)
            transform = ("lutrgb" if pixel.startswith("rgb") else "lutyuv") + "=c0=val+1:c1=val+3:c2=val+7:c3=val+11"
            for placement, binary in programs.items():
                prefix = args.artifacts / f"{stage}-{pixel}-{placement}"
                output = prefix.with_suffix(".raw")
                command = [binary, "-hide_banner", "-nostdin", "-loglevel", "error", "-threads", "1",
                           "-filter_threads", "1", "-f", "rawvideo", "-pix_fmt", pixel, "-video_size", "128x96",
                           "-framerate", "1", "-i", raw, "-vf", transform, "-frames:v", "4", "-pix_fmt", pixel,
                           "-c:v", "rawvideo", "-threads", "1", "-f", "rawvideo", "-y", output]
                original = originals.get(stage, originals["7"])[pixel][placement]
                result = observe(command, prefix.with_suffix(".cg"), marker=original["root"], check=args.check_only)
                wire = output.read_bytes()
                if placement == "stock":
                    stock_wires[pixel] = wire
                if not args.check_only:
                    result["calls"] = lut_calls(prefix.with_suffix(".cg"))
                if len(wire) != original["bytes"] or wire != stock_wires[pixel]:
                    raise RuntimeError(f"{stage} {pixel} {placement} differs from the full stock output")
                rows.append(dict(stage=stage, pixel=pixel, placement=placement, frames=4, output_bytes=len(wire),
                                 marker=original["root"], historical_Ir=original["Ir"] if stage in originals else None,
                                 **result))
    return rows
