"""Select reproducible SDK dithering in otherwise ordinary FFmpeg test binaries."""
from pathlib import Path
import subprocess
from upstream.qoi_upstream_check import link_line
from upstream.registered_client import registered_object

HERE = Path(__file__).resolve().parent


def seeded_objects(build, work, name="lcevc", *, include_filter=False):
    """Prepend these objects to the existing static FFmpeg client link command."""
    runtime = Path("libavcodec/lcevcdec.c")
    shim = registered_object(build, runtime, HERE / "lcevc_sdk_seed.c", work / (name + "-seed.o"))
    objects = [shim]
    sources = [runtime]
    if include_filter and "#define CONFIG_LCEVC_FILTER 1" in (build / "config_components.h").read_text().splitlines():
        sources.append(Path("libavfilter/vf_lcevc.c"))
    for src in sources:
        obj = work / f"{name}-{src.stem}.o"
        objects.append(registered_object(build, src, build / "src" / src, obj,
                                         "-DLCEVC_InitializeDecoder=lcdf_seeded_init"))
    return objects


def seeded_cli(build, work, name="ffmpeg", *, extra_objects=()):
    """Relink the configured FFmpeg CLI with the same deterministic SDK seed."""
    objects = seeded_objects(build, work, name, include_filter=True)
    exe = work / name
    args = link_line(build)
    args[1:1] = [*extra_objects, *objects]
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe
