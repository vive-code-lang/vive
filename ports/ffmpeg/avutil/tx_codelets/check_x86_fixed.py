"""Compare checked FFT16/FFT32 with FFmpeg's original Linux x86-64 AVX/FMA3 codelets."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import export_sources

NAMES = ("x86_fft_fixed_output", "x86_fft16_registers")


def register_controls(original, source, scratch, stock, assembler):
    """Run the unmodified FFT16 macro in both physical allocations at length 64."""
    prefix = original.read_text().split("%macro FFT15 ", 1)[0]
    placements = {"a": (1, 5, 3, 7, 12, 13, 10, 11), "b": (8, 9, 10, 11, 14, 15, 12, 13)}
    stubs = []
    for isa in ("avx", "fma3"):
        for name, slots in placements.items():
            regs = [f"m{i}" for i in slots]
            stubs.extend([f"INIT_YMM {isa}", f"cglobal fixed16_regs_{name}, 1, 1, 16, bank"])
            stubs.extend(f"    movaps {reg}, [bankq + {32 * i}]" for i, reg in enumerate(regs[:4]))
            stubs.append("    FFT16 " + ", ".join(regs))
            stubs.extend(f"    movaps [bankq + {32 * i}], {reg}" for i, reg in enumerate(regs[:4]))
            stubs.append("    RET")
    asm = scratch / "register_controls.asm"
    asm.write_text(prefix + "\n".join(stubs) + "\n")
    obj = asm.with_suffix(".o")
    subprocess.run([assembler, "-f", "elf64", f"-I{stock}/", f"-I{source}/",
                    f"-I{original.parent}/", f"-P{stock}/config.asm", "-o", obj, asm], check=True)
    return obj


def compare(stock, scratch, generated, runtime, cc, cflags):
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    source = (stock / "src").resolve()
    original = source / "libavutil/x86/tx_float.asm"
    controls = register_controls(original, source, scratch, stock, config["X86ASM"])
    exe = scratch / "x86_fixed_probe"
    subprocess.run([cc or config["CC"], "-std=c11", "-O2", "-fPIC", "-fno-math-errno", "-fno-signed-zeros",
                    *cflags, "-I", runtime, "-I", stock, "-I", source, HERE / "x86_fixed_probe.c",
                    *(generated / (name + ".c") for name in NAMES), controls, stock / "libavutil/libavutil.a",
                    *shlex.split(config["EXTRALIBS-avutil"]), "-o", exe], check=True)
    return subprocess.run([exe]).returncode


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--generated", type=Path, help="reuse previously emitted checked C")
    parser.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=ROOT / "core/runtime")
    parser.add_argument("--cc", help="override the configured C compiler")
    parser.add_argument("--cflag", action="append", default=[])
    args = parser.parse_args()
    scratch = args.scratch.resolve()
    scratch.mkdir(parents=True, exist_ok=True)
    generated = args.generated.resolve() if args.generated else scratch / "generated"
    if not args.generated:
        grants = [arg for name in ("x86_fft_numeric.vive", "numeric.vive")
                  for arg in ("--trust-foreign-module", HERE / name)]
        export_sources(args.native_c.resolve(), generated, [(HERE / "x86_fixed.vive", NAMES)], grants=grants)
    sys.exit(compare(args.stock.resolve(), scratch, generated, args.runtime.resolve(), args.cc, args.cflag))
