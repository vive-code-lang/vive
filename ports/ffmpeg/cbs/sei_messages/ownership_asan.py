"""Run the recycled SEI extension lifetime through AddressSanitizer on all three codecs."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from cbs.sei_messages.check import link_line, native_fix


def instrumentation(build, work, cc):
    source = build / "src"
    flags = ["-std=c17", "-O1", "-g", "-fsanitize=address", "-fno-omit-frame-pointer",
             "-DHAVE_AV_CONFIG_H", "-I", build, "-I", source, "-include", source / "libavutil/internal.h"]
    objects = []
    for c in (HERE / "ownership_asan.c", source / "libavutil/mem.c", source / "libavutil/refstruct.c"):
        path = work / (c.stem + ".o")
        defines = ["-DBUILDING_avutil"] if c.parent.name == "libavutil" else []
        subprocess.run([cc, *flags, *defines, "-c", c, "-o", path], check=True)
        objects.append(path)
    return objects


def executable(build, work, objects, name, cc):
    args = [arg for arg in link_line(build) if not arg.endswith(".o")]
    args[0] = cc
    exe = work / name
    args[1:1] = ["-fsanitize=address", *objects]
    args[args.index("-o")+1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def check(stock, candidate, work, cc):
    baseline, checked = work/"native", work/"surface"
    baseline.mkdir()
    checked.mkdir()
    stock_objects = instrumentation(stock, baseline, cc)
    surface_objects = instrumentation(candidate, checked, cc)
    fixed = native_fix(stock, baseline)
    binaries = {"pinned": executable(stock, baseline, stock_objects, "pinned", cc),
                "corrected_native": executable(stock, baseline, [*stock_objects, fixed], "corrected", cc),
                "surface": executable(candidate, checked, surface_objects, "checked", cc)}
    result = {}
    for variant, exe in binaries.items():
        result[variant] = {}
        for codec in ("avc","hevc","vvc"):
            run = subprocess.run([exe, codec], capture_output=True, env={**os.environ, "ASAN_OPTIONS":"detect_leaks=0"})
            (work/(variant+"-"+codec+".log")).write_bytes(run.stdout+run.stderr)
            if variant == "pinned":
                if (run.returncode == 0 or b"heap-use-after-free" not in run.stderr or
                        b"append extension=1 bits=5 size=9" not in run.stdout):
                    raise AssertionError(f"{codec}: expected ASan to detect release of the stale extension")
            elif run.returncode or run.stdout != b"append extension=0 bits=0 size=0\n":
                raise AssertionError(f"{variant} {codec}: {run.stdout!r} {run.stderr[-500:]!r}")
            result[variant][codec] = {"exit":run.returncode, "heap_use_after_free":b"heap-use-after-free" in run.stderr}
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--cc", default=os.environ.get("CC","cc"))
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-cbs-extension-asan-") as tmp:
        result = check(a.stock.resolve(),a.candidate.resolve(),Path(tmp),a.cc)
    text = json.dumps(result,indent=2)+"\n"
    if a.report: a.report.write_text(text)
    print(text,end="")
