"""Run original backpointer cases against stock libavutil, checked Core and Surface."""
import argparse
import ctypes
import json
import platform
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / "core"
SENTINEL = 0x95b7ce43112d08fa


def read(path):
    return json.loads(path.read_text())


def save(path, data):
    path.write_text(json.dumps(data, separators=(",", ":")) + "\n")


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def observed_library(library, cases):
    byte, word = ctypes.c_uint8, ctypes.c_uint64
    pointer = ctypes.POINTER(byte)
    fn = ctypes.CDLL(str(library)).vive_backpointer
    fn.argtypes = [pointer, ctypes.c_size_t, word, word, ctypes.POINTER(word)]
    fn.restype = ctypes.c_bool
    observations = []
    for row in cases:
        physical = [0xa5, 0x69, *row["bytes"], 0xda, 0x2c, 0xf1]
        backing = (byte * len(physical))(*physical)
        output = word(SENTINEL)
        ok = fn(ctypes.cast(ctypes.byref(backing, 2), pointer), len(row["bytes"]),
                row["back"], row["count"], ctypes.byref(output))
        result = dict(id=row["id"], ok=ok, output=output.value, backing=list(backing))
        expected = row["word"]
        require(result == dict(id=row["id"], ok=expected is not None,
                               output=SENTINEL if expected is None else expected,
                               backing=[0xa5, 0x69, *row["final"], 0xda, 0x2c, 0xf1]), result)
        observations.append(result)
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arm", choices=("core", "inline", "shared"))
    parser.add_argument("out", type=Path)
    parser.add_argument("--lake", type=Path, required=True)
    parser.add_argument("--stock", type=Path, required=True, help="linkable FFmpeg 8.1.1 libavutil")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    out = args.out.resolve() / args.arm
    out.mkdir(parents=True)
    commands = []

    def run(label, argv, cwd=ROOT):
        result = subprocess.run(list(map(str, argv)), text=True, capture_output=True, cwd=cwd)
        commands.append(dict(label=label, argv=list(map(str, argv)), status=result.returncode,
                             stderr=result.stderr))
        save(out / "commands.json", commands)
        if result.returncode:
            raise RuntimeError(f"{label}: {result.stderr}")
        return result.stdout

    save(out / "profile.json", dict(head=run("revision", ["git", "rev-parse", "HEAD"]).strip(),
         host=platform.platform(), cc=run("cc", [args.cc, "--version"]), lake=run("lake", [args.lake, "--version"])))
    cases = read(HERE / "CASES.json")
    if args.arm == "core":
        program, entry = ROOT / "ports/ffmpeg/avutil/backptr/backptr.vive", "av_backptr"
    else:
        source = HERE / "source.vive"
        run("source-check", [ROOT / "surface/vive", "check", source])
        api = json.loads(run("api", [ROOT / "surface/vive", "api", source, "--entry", "copy"]))
        save(out / "api.json", api)
        api.pop("fingerprint")
        require(api == read(HERE / "API.json"), "closed public API")
        program, entry = out / "program.vive", "surface_export"
        run("emit", [ROOT / "surface/vive", "emit-core-export", source, "--entry", "copy",
                     "--calls", args.arm, "--output", program])
    run("core-check", [CORE / ".lake/build/bin/vive", "check", program])
    tape = out / "input.json"
    save(tape, [dict(id=r["id"], mutable=True, bytes=r["bytes"], inputs=[r["back"], r["count"]]) for r in cases])
    ref = json.loads(run("reference", [args.lake, "env", "lean", "--run",
                         ROOT / "surface/tests/libraries/byte-values/Reference.lean", program, entry, tape], CORE))
    save(out / "reference.json", ref)
    for row, observed in zip(cases, ref, strict=True):
        valid = row["word"] is not None
        require(observed == dict(id=row["id"], ok=valid, words=[row["word"]] if valid else [],
                                 fault=None, bytes=row["final"], memory_count=1,
                                 allocations=0, owners_created=0, owners_released=[], elements_held=0), observed)
    unit = out / "unit.c"
    unit.write_text(run("native-export", [CORE / ".lake/build/bin/nativeC", "export", program, entry, "vive_backpointer"]))
    abi = out / "abi.h"
    abi.write_text("#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n"
                   "bool vive_backpointer(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);\n")
    for opt in ("O0", "O3"):
        library = out / (opt + (".dylib" if platform.system() == "Darwin" else ".so"))
        flags = [args.cc, "-std=c11", "-" + opt, "-I", CORE / "runtime", "-include", abi]
        run("library-" + opt, [*flags, "-fPIC", "-dynamiclib" if platform.system() == "Darwin" else "-shared",
                               unit, "-o", library])
        save(out / (opt + "-manual.json"), observed_library(library, cases))
        binary = out / (opt + "-grid")
        run("link-grid-" + opt, [*flags, HERE / "check.c", library, args.stock.resolve(), "-o", binary])
        grid = json.loads(run("upstream-grid-" + opt, [binary]))
        require(grid == dict(stock_calls=25740, short_refusals=25155, extreme_refusals=2), grid)
        save(out / (opt + "-grid.json"), grid)
    print(args.arm, len(cases), "manual Reference and two native runs; two complete upstream grids", flush=True)


if __name__ == "__main__":
    main()
