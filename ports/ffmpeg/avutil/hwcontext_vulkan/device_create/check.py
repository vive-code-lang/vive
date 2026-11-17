"""Compare device creation, selection and extension negotiation with the configured FFmpeg provider."""
import argparse
from pathlib import Path
import shlex
from shutil import copyfile
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avutil.local_exports import archive_exports
from avutil.hwcontext_vulkan.device_create.build import WORKERS, extension_catalog


def compare(args):
    work = args.work.resolve()
    source = (args.build / "src").resolve()
    stock = source / "libavutil/hwcontext_vulkan.c"
    config = dict(line.split("=", 1) for line in (args.build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    exports = work / "exports"
    exports.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, exports / header.name)
    (exports / "vk_device_extension_catalog.h").write_text(extension_catalog(args.native))
    groups = [(HERE.parent / (name + ".vive"), roots, (HERE.parent / (name + ".vive"),))
              for name, roots in WORKERS.items()]
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else []
    archive = archive_exports(exports, args.native, args.runtime, args.cc, "vk_device_create_api.h",
                              "libvk_device_create.a", groups, flags=flags)
    compile_flags = ["-std=c11", "-O2", "-g", "-DHAVE_AV_CONFIG_H", *flags, "-ffunction-sections", "-fdata-sections",
                     *shlex.split(config["CPPFLAGS"]), "-I", args.build, "-I", source, "-I", args.headers,
                     "-iquote", stock.parent, "-I", exports]
    libraries = [args.build / "libavutil/libavutil.a", *shlex.split(config["EXTRALIBS-avutil"])]
    outputs = []
    for arm, provider in (("stock", stock), ("selected", args.selected.resolve())):
        exe = work / arm
        subprocess.run([args.cc, *compile_flags, f'-DVIVE_VK_BACKEND_SOURCE="{provider}"',
                        HERE / "check.c", "-Wl,--gc-sections", *([archive] if arm == "selected" else []),
                        *libraries, "-o", exe], check=True)
        with exe.with_suffix(".out").open("wb") as out, exe.with_suffix(".err").open("wb") as err:
            subprocess.run([exe], stdout=out, stderr=err, check=True)
        outputs.append(exe.with_suffix(".out").read_bytes())
    if outputs[0] != outputs[1]:
        raise SystemExit(f"Device-creation transcripts differ in {work}")
    lines = outputs[1].splitlines()
    print(f"Matched {len(lines)} lines, {len(outputs[1])} bytes. {lines[-1].decode()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "headers", "selected", "native", "runtime", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--sanitize", action="store_true")
    compare(parser.parse_args())
