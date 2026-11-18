"""Exercise Vulkan format negotiation and the real registered device on one configured FFmpeg build."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.hwcontext_vulkan.build import ROOTS, library


def compare(stock, native, runtime, headers, work, cc, sanitize):
    source = (stock / "src").resolve()
    upstream = source / "libavutil/hwcontext_vulkan.c"
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    work.mkdir(parents=True, exist_ok=True)
    checked = work / "selected/libavutil/hwcontext_vulkan.c"
    checked.parent.mkdir(parents=True, exist_ok=True)
    checked.write_bytes(upstream.read_bytes())
    (checked.parent.parent / "configure").write_bytes((source / "configure").read_bytes())
    subprocess.run(["patch", "-s", "-p1", "-i", HERE / "ffmpeg.patch"], cwd=checked.parent.parent, check=True)
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    link = work / "exports"
    archive = library(link, native, cc, runtime, flags=flags)
    compile_flags = ["-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", *flags, *shlex.split(config["CPPFLAGS"]), "-I", stock, "-I", source,
                     "-iquote", upstream.parent, "-I", link]
    if headers:
        compile_flags.extend(("-I", headers))
    libs = [stock / "libavutil/libavutil.a", *shlex.split(config["EXTRALIBS-avutil"])]
    outputs = {}
    for arm, provider in (("stock", upstream), ("surface", checked)):
        arm_flags = compile_flags + (["-DCONFIG_LIBVIVE_HWCONTEXT_VULKAN=1"] if arm == "surface" else [])
        arm_dir = work / arm
        arm_dir.mkdir(exist_ok=True)
        obj = arm_dir / "hwcontext_vulkan.o"
        subprocess.run([cc, *arm_flags, "-Werror=missing-prototypes", "-c", provider, "-o", obj], check=True)
        imports = {line.split()[-1].lstrip("_") for line in subprocess.check_output(["nm", "-u", obj], text=True).splitlines()}
        if arm == "surface" and not {"vive_" + root for root in ROOTS} <= imports:
            raise RuntimeError(f"missing registered Vulkan roots in {obj}")
        symbols = [archive] if arm == "surface" else []
        private = [f'-DVIVE_VK_BACKEND_SOURCE="{provider}"', *(["-DVIVE_VK_CHECKED"] if arm == "surface" else [])]
        cases = [("formats", [*private, HERE / "format_check.c"]), ("queues", [*private, HERE / "queue_check.c"]),
                 ("sync", [*private, HERE / "sync_check.c"]), ("host", [*private, HERE / "host_copy_check.c"]), ("buffer", [*private, HERE / "buffer_check.c"]), ("features", [*private, HERE / "features_check.c"]), ("pool", [HERE / "pool/native_check.c", obj]), ("device", [HERE.parent / "hwcontext/native_check.c", obj])]
        for name, inputs in cases:
            exe = arm_dir / name
            subprocess.run([cc, *arm_flags, *inputs, *symbols, *libs, "-o", exe], check=True)
            with (arm_dir / (name + ".out")).open("wb") as out, (arm_dir / (name + ".err")).open("wb") as err:
                subprocess.run([exe, "vulkan"], stdout=out, stderr=err, check=True)
            outputs[arm, name] = (arm_dir / (name + ".out")).read_bytes()
    for name in ("formats", "queues", "sync", "host", "buffer", "features", "pool", "device"):
        expected, actual = outputs["stock", name], outputs["surface", name]
        if not expected or expected != actual:
            raise RuntimeError(f"Vulkan {name} differs; transcripts are in {work}")
        print(f"{name} matched {len(expected)} bytes")
    print((work / "surface/formats.err").read_text().strip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", required=True, type=Path)
    parser.add_argument("--native", required=True, type=Path)
    parser.add_argument("--runtime", required=True, type=Path)
    parser.add_argument("--headers", type=Path, help="Vulkan SDK include directory")
    parser.add_argument("--work", required=True, type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    compare(args.stock.resolve(), args.native.resolve(), args.runtime.resolve(), args.headers, args.work.resolve(),
            args.cc, args.sanitize)
