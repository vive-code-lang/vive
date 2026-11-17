"""Run the registered Vulkan derive callback and compare SDK calls and downstream selectors."""
import argparse
from pathlib import Path
import re
import shlex
import subprocess

HERE = Path(__file__).resolve().parent

def trace(args, arm, provider, flags, libs):
    out = args.work / arm
    out.mkdir(parents=True, exist_ok=True)
    text = provider.read_text()
    marker = "#include <vk_derive_adapter.h>" if "#include <vk_derive_adapter.h>" in text else "static int vulkan_device_derive("
    (out / "trace_provider.c").write_text(text.replace(marker, '#include "trace_hooks.h"\n' + marker, 1))
    config = (args.build / "config.h").read_text()
    for feature in ("VAAPI", "LIBDRM", "CUDA"):
        config = re.sub(rf"^#define CONFIG_{feature} [01]$", f"#define CONFIG_{feature} {int(feature in args.feature)}", config, flags=re.M)
    (out / "config.h").write_text(config)
    exe = out / ("trace.exe" if args.runner else "trace")
    source = (args.build / "src").resolve()
    command = [args.cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-ffunction-sections", "-fdata-sections", *flags,
               "-I", out, "-I", HERE, "-I", args.build, "-I", source, "-iquote", source / "libavutil"]
    for header in args.include:
        command.extend(("-I", header))
    if args.sanitize:
        command.extend(("-fsanitize=address,undefined", "-fno-sanitize-recover=all"))
    if args.runner:
        command.append("-static")
    command.extend((HERE / "trace.c", "-Wl,--gc-sections"))
    if arm == "selected":
        command.extend(args.library)
    command.extend((args.build / "libavutil/libavutil.a", *libs, *args.extra_lib, "-o", exe))
    subprocess.run(command, check=True)
    with (out / "trace.out").open("wb") as stdout, (out / "trace.err").open("wb") as stderr:
        subprocess.run([*args.runner, exe], stdout=stdout, stderr=stderr, check=True)
    return (out / "trace.out").read_bytes()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--stock-source", type=Path)
    parser.add_argument("--selected", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--include", type=Path, action="append", default=[])
    parser.add_argument("--library", type=Path, action="append", default=[])
    parser.add_argument("--extra-lib", action="append", default=[])
    parser.add_argument("--feature", choices=("VAAPI", "LIBDRM", "CUDA"), action="append", default=[])
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--runner", type=Path, nargs=1, default=[])
    args = parser.parse_args()
    config = dict(line.split("=", 1) for line in (args.build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    source = (args.build / "src").resolve()
    flags = shlex.split(config["CPPFLAGS"].replace("$(SRC_PATH)", str(source)))
    libs = shlex.split(config["EXTRALIBS-avutil"])
    stock = trace(args, "stock", args.stock_source or source / "libavutil/hwcontext_vulkan.c", flags, libs)
    selected = trace(args, "selected", args.selected, flags, libs)
    if stock != selected:
        raise SystemExit(f"stock/selected derive transcripts differ in {args.work}")
    print(selected.splitlines()[-1].decode(), f"{len(selected)} identical bytes")
