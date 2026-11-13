"""Compare the sized AV1 header kernel with the original tape and manual windows."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / "core"
ORIGINAL = ROOT / "surface/tests/libraries/borrowed-bytes/av1"
sys.path.insert(0, str(ORIGINAL))
from tape import decode


def cohorts():
    manual = json.loads((ORIGINAL / "header-cases.json").read_text())

    def header(label, data, valid, payload):
        return dict(id=label, bytes=data, inputs=[], ok=True,
                    words=[1, *payload] if valid else [0, 0, 0, 0])

    return {
        "original": [header(str(i), row["bytes"], row["ok"], row["words"])
                     for i, row in enumerate(decode((ORIGINAL / "headers.bin").read_bytes()), 1)],
        "literal": [header(row["id"], list(bytes.fromhex(row["hex"])), row["ok"], row.get("words"))
                    for row in manual["headers"]],
        "window": [dict(id=row["id"], bytes=list(bytes.fromhex(row["hex"])),
                        inputs=[row["first"], row["end"]], ok=not row.get("trap", False),
                        words=row.get("words", [])) for row in manual["windows"]],
    }


def save(path, data):
    path.write_text(json.dumps(data, separators=(",", ":")) + "\n")


def require(condition, description):
    if not condition:
        raise ValueError(description)


def observe(library, entry, rows):
    byte = ctypes.c_uint8
    word = ctypes.c_uint64
    byte_pointer = ctypes.POINTER(byte)
    word_pointer = ctypes.POINTER(word)
    fn = ctypes.CDLL(str(library)).vive_av1
    fn.argtypes = [byte_pointer, ctypes.c_size_t] + ([word, word] if entry == "window" else []) + [word_pointer] * 4
    fn.restype = ctypes.c_bool
    sentinels = [0x969c01a244000000 + i for i in range(4)]
    observations = []
    for row in rows:
        physical = [0xd1, 0x57, *row["bytes"], 0x9d, 0xe3, 0x28]
        buffer = (byte * len(physical))(*physical)
        start = ctypes.cast(ctypes.byref(buffer, 2), byte_pointer)
        outputs = [word(value) for value in sentinels]
        ok = fn(start, len(row["bytes"]), *row["inputs"], *(ctypes.byref(value) for value in outputs))
        values = [value.value for value in outputs]
        observed = [row["id"], ok, values, list(buffer)]
        require(ok == row["ok"] and values == (row["words"] if ok else sentinels) and list(buffer) == physical,
                f"{entry}/{row['id']}: {observed} versus {row}")
        observations.append(observed)
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arm", choices=("core", "inline", "shared"))
    parser.add_argument("out", type=Path)
    parser.add_argument("--lake", type=Path, required=True)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    args = parser.parse_args()
    out = args.out.resolve() / args.arm
    out.mkdir(parents=True)
    commands = []

    def run(label, argv, *, cwd=ROOT, output=None):
        result = subprocess.run(list(map(str, argv)), capture_output=True, text=True, cwd=cwd)
        commands.append(dict(label=label, argv=list(map(str, argv)), cwd=str(cwd),
                             status=result.returncode, stderr=result.stderr))
        save(out / "commands.json", commands)
        if output is not None:
            output.write_text(result.stdout)
        if result.returncode:
            raise RuntimeError(f"{label}: {result.stderr}")
        return result.stdout

    data = cohorts()
    source = HERE / "source.vive"
    expected_apis = json.loads((HERE / "APIS.json").read_text())
    head = run("revision", ["git", "rev-parse", "HEAD"]).strip()
    save(out / "profile.json", dict(revision=head, lake=run("lake", [args.lake, "--version"]),
                                    cc=run("cc", [args.cc, "--version"]), platform=sys.platform))
    if args.arm != "core":
        (out / "source.vive").write_bytes(source.read_bytes())
        run("check-source", [ROOT / "surface/vive", "check", source], output=out / "source-check.json")
    for entry, suites in (("header", ("original", "literal")), ("window", ("window",))):
        folder = out / entry
        folder.mkdir()
        if args.arm == "core":
            program, symbol = ((ORIGINAL / "costs/control.vive", "surface_export") if entry == "header"
                               else (ORIGINAL / "window-control.vive", "window"))
        else:
            cli = [ROOT / "surface/vive"]
            api = json.loads(run("api", [*cli, "api", source, "--entry", entry], output=folder / "api.json"))
            fingerprint = api.pop("fingerprint")
            require(bool(fingerprint) and api == expected_apis[entry], f"{entry} public API")
            context = json.loads(run("context", [sys.executable, ROOT / "surface/tools/context.py",
                                     source, "--entry", entry, "--dependencies"], output=folder / "context.json"))
            selected = {"header"} if entry == "header" else {"header", "window"}
            require(set(context["functions"]) == selected, f"{entry} selected closure")
            program, symbol = folder / "program.vive", "surface_export"
            run("emit", [*cli, "emit-core-export", source, "--entry", entry, "--calls", args.arm,
                         "--output", program])
        run("check-core", [CORE / ".lake/build/bin/vive", "check", program], output=folder / "core-check.json")
        for name in suites:
            rows = data[name]
            tape = folder / (name + "-input.json")
            save(tape, rows)
            result = json.loads(run("reference-" + name, [args.lake, "env", "lean", "--run",
                                ORIGINAL / "Reference.lean", program, symbol, tape], cwd=CORE,
                                output=folder / (name + "-reference.json")))
            ok = sum(row["ok"] for row in rows)
            require(result == dict(cases=len(rows), accepted=ok, refused=len(rows)-ok,
                                   unchanged_memory=len(rows), allocations=0), f"{entry}/{name} reference")
        unit = folder / "unit.c"
        run("native-export", [CORE / ".lake/build/bin/nativeC", "export", program, symbol, "vive_av1"], output=unit)
        header = folder / "abi.h"
        args_c = ["const uint8_t *", "size_t"] + (["uint64_t"] * 2 if entry == "window" else []) + ["uint64_t *"] * 4
        header.write_text("#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\nbool vive_av1("
                          + ", ".join(args_c) + ");\n")
        for optimization in ("O0", "O3"):
            library = folder / (optimization + (".dylib" if sys.platform == "darwin" else ".so"))
            link = "-dynamiclib" if sys.platform == "darwin" else "-shared"
            run("compile-" + optimization, [args.cc, "-" + optimization, "-std=c11", "-fPIC", link,
                                            "-I", CORE / "runtime", "-include", header, unit, "-o", library])
            for name in suites:
                save(folder / (name + "-" + optimization + ".json"), observe(library, entry, data[name]))
        print(args.arm, entry, [(name, len(data[name])) for name in suites], "passed", flush=True)


if __name__ == "__main__":
    main()
