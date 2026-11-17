"""Compare checked block execution directly with FFmpeg's original x86 SIMD chains."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def compare_vectors(stock, link, out, cc="clang"):
    """Return the number of matched chains, or None if the x86 oracle is unavailable."""
    stock = Path(stock).resolve()
    config = (stock / "config.h").read_text().splitlines()
    if not all(f"#define {name} 1" in config for name in ("ARCH_X86_64", "HAVE_X86ASM", "CONFIG_UNSTABLE")):
        return None
    make = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                if "=" in line and not line.startswith("#"))
    exe = Path(out).resolve() / "vector-execute"
    extra = [arg for library in ("swscale", "avutil") for arg in shlex.split(make["EXTRALIBS-" + library])]
    subprocess.run([cc, "-std=c17", "-O2", "-Wno-switch", "-I", stock, "-I", (stock / "src").resolve(),
                    HERE / "vector_execute.c", stock / "libswscale/libswscale.a", stock / "libavutil/libavutil.a",
                    "-L", Path(link).resolve(), "-lvive_swscale_graph", *extra, "-o", exe], check=True)
    result = subprocess.run([exe], stdout=subprocess.PIPE, text=True)
    if result.returncode == 77:
        return None
    result.check_returncode()
    return int(result.stdout.split(maxsplit=1)[0])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--link", type=Path, required=True)
    p.add_argument("--cc", default="clang")
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-sws-vector-") as tmp:
        count = compare_vectors(args.stock, args.link, tmp, args.cc)
    print("No native AVX2 oracle in this build" if count is None else f"{count} x86 operation chains matched")
