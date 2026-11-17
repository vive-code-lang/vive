"""Compare FFmpeg's DRM/VAAPI mapping callbacks at instrumented FFmpeg, Vulkan and OS boundaries."""
import argparse
from pathlib import Path
import re
import shlex
import subprocess

HERE = Path(__file__).resolve().parent


def trace(arm, provider, args, config):
    out = args.work / arm
    out.mkdir(parents=True, exist_ok=True)
    src = provider.read_text()
    # Include the test doubles only around the callbacks under test. The rest of
    # the registered provider and FFmpeg's other archives use their normal ABI.
    start = src.index("static void vulkan_unmap_from_drm(")
    marker = "#include <vk_drm_adapter.h>"
    if marker in src:
        end = src.index(marker, start) + len(marker) + 1
    else:
        end = src.index("static int vulkan_map_from(", start)
    names = re.findall(r"^#define (\w+) trace_\w+$", (HERE / "trace_hooks.h").read_text(), re.M)
    src = (src[:start] + '#include "trace_hooks.h"\n' + src[start:end] +
           "".join(f"#undef {name}\n" for name in names) + src[end:])
    (out / "trace_provider.c").write_text(src)
    # libavutil.a may have been built without DRM/VAAPI. Only the provider TU
    # requires these features: the fixture supplies the map and VA callbacks.
    cfg = (args.build / "config.h").read_text()
    for opt in ("CONFIG_LIBDRM", "CONFIG_VAAPI", "HAVE_LINUX_DMA_BUF_H"):
        cfg, n = re.subn(rf"^#define {opt} [01]$", f"#define {opt} 1", cfg, flags=re.M)
        if n != 1:
            raise ValueError(f"unknown build configuration for {opt}")
    (out / "config.h").write_text(cfg)
    source = (args.build / "src").resolve()
    command = [args.cc, "-std=c11", "-O2", "-g", "-DHAVE_AV_CONFIG_H",
               "-ffunction-sections", "-fdata-sections", *shlex.split(config["CPPFLAGS"]),
               "-I", out, "-I", HERE, "-I", args.build, "-I", source, "-iquote", source / "libavutil"]
    for inc in args.include:
        command.extend(("-I", inc))
    if args.sanitize:
        command.extend(("-fsanitize=address,undefined", "-fno-sanitize-recover=all"))
    exe = out / "trace"
    command.extend((HERE / "trace.c", "-Wl,--gc-sections"))
    if arm == "selected":
        command.extend(args.library)
    command.extend((args.build / "libavutil/libavutil.a", *shlex.split(config["EXTRALIBS-avutil"]),
                    "-ldrm", "-l:libva.so.2", "-o", exe))
    subprocess.run(command, check=True)
    with (out / "trace.out").open("wb") as stdout, (out / "trace.err").open("wb") as stderr:
        subprocess.run([exe], stdout=stdout, stderr=stderr, check=True)
    print(arm, (out / "trace.err").read_text().strip(), flush=True)
    return (out / "trace.out").read_bytes()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True, help="configured FFmpeg build with libavutil.a")
    parser.add_argument("--selected", type=Path, help="combined selected backend source")
    parser.add_argument("--stock-source", type=Path, help="explicit stock provider source")
    parser.add_argument("--include", type=Path, action="append", default=[])
    parser.add_argument("--library", type=Path, action="append", default=[])
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    cfg = dict(line.split("=", 1) for line in (args.build / "ffbuild/config.mak").read_text().splitlines()
               if "=" in line and not line.startswith("#"))
    expected = trace("stock", args.stock_source or args.build / "src/libavutil/hwcontext_vulkan.c", args, cfg)
    if args.selected:
        actual = trace("selected", args.selected, args, cfg)
        if actual != expected:
            raise SystemExit(f"transcripts differ; compare {args.work}/{{stock,selected}}/trace.out")
        print(f"matched {len(actual.splitlines())} traces, {len(actual)} bytes")
