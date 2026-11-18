"""Compare Vulkan shader source, SPIR-V, refusals, and downloaded frame pixels."""
import argparse
from itertools import zip_longest
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def client(build, target, cc):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    dirs = [v for key in ("CPPFLAGS", "CFLAGS", "LDFLAGS") for v in shlex.split(config.get(key, ""))
            if v.startswith(("-I", "-L"))]
    libs = [v for name in ("swscale", "avutil") for v in shlex.split(config["EXTRALIBS-" + name])]
    subprocess.run([cc, "-O2", "-std=c11", "-I", build, "-I", (build / "src").resolve(), *dirs,
                    HERE / "compare.c", build / "libswscale/libswscale.a", build / "libavutil/libavutil.a",
                    *libs, "-o", target], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    config = (args.vive / "config.h").read_text().splitlines()
    spirv = any(f"#define CONFIG_{lib} 1" in config for lib in ("LIBGLSLANG", "LIBSHADERC"))
    with TemporaryDirectory() as root:
        root = Path(root)
        for name, tree in (("stock", args.stock), ("vive", args.vive)):
            client(tree, root / name, args.cc)
        attempts = [("direct", n) for n in range(1, 5)] + [("frame", n) for n in range(36)]
        attempts += [("dispatch", n) for n in range(8)]
        shaders = frames = dispatches = 0
        cases = 0
        expected_pixels = b""
        for category, index in attempts:
            pair = [subprocess.run([root / name, name, category, str(index)], stdout=subprocess.PIPE,
                                   check=True).stdout for name in ("stock", "vive")]
            for a, b in zip_longest(*(data.splitlines() for data in pair)):
                if a != b:
                    raise ValueError(f"{category} {index}: stock {(a or b'')[:100]!r}, Vive {(b or b'')[:100]!r}")
            if (category, index) == ("frame", 1):
                expected_pixels = pair[0].partition(b"result 0\n")[2].partition(b"summary ")[0]
            data = pair[0].splitlines()
            _, compiled, pixels = data[-1].split()
            shaders += int(compiled)
            if category == "dispatch":
                dispatches += int(pixels)
            else:
                frames += int(pixels)
            cases += sum(row.startswith((b"frame ", b"direct ", b"dispatch ")) for row in data)
        if bool(shaders) != spirv or not frames or (spirv and dispatches != 8):
            raise ValueError("the Vulkan device produced no shaders or downloadable public frames")
        lifecycle = subprocess.run([root / "vive", "vive", "lifetime", "0"], stdout=subprocess.PIPE, check=True)
        if int(lifecycle.stdout.splitlines()[-1].split()[-1]) != 20:
            raise ValueError("device-switch series did not produce 20 downloadable frames")
        recovery = ""
        if spirv:
            retry = subprocess.run([root / "vive", "vive", "retry", "0"], stdout=subprocess.PIPE, check=True)
            if int(retry.stdout.splitlines()[-1].split()[-1]) != 1:
                raise ValueError("frame with mutable storage views did not recover")
            limited = subprocess.run([root / "vive", "vive", "limits", "0"], stdout=subprocess.PIPE, check=True)
            actual = limited.stdout.partition(b"result 0\n")[2].partition(b"summary ")[0]
            if (not expected_pixels or actual != expected_pixels or
                    b"local_size_x = 7, local_size_y = 5" not in limited.stdout):
                raise ValueError("workgroup constrained by device limits changed the downloaded pixels")
            recovery = ", immutable-view retry and a device-limited 7x5 dispatch"
        print(f"{cases} Vulkan cases matched, {shaders} exact GLSL/SPIR-V pairs, "
              f"{frames} public frames and {dispatches} typed dispatches matched the independent pixels. "
              f"20 device switches{recovery} and teardown passed")


if __name__ == "__main__":
    main()
