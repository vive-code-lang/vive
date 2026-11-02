"""Reissue the original scoped comparator or bind the shipping stdlib to its caller."""
import gzip
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ISSUERS = {"historical": "258d5e6309df03956df58446a8d6661fde73c5d7",
           "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
           "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
CFLAGS = ["-O3", "-march=x86-64-v3"]
RFLAGS = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort"]
DECL = """private foreign trusted nounwind proc begin c sort_clock_begin in point:word ok = err =
private foreign trusted nounwind proc finish c sort_clock_end in point:word ok = err =

"""
WINDOW = """  call begin cut -> window window
window:
  split.call sort_half<P> vec cut policy which else failed_window
  call finish cut -> folded folded
failed_window:
  call finish cut -> failed failed
folded:"""


def load(name):
    return json.loads(gzip.decompress((HERE / name).read_bytes()))


def core(args, role):
    supplied = getattr(args, role + "_core")
    if supplied: return supplied.resolve()
    base = args.cache / "issuers" / role
    folder = base / "core"
    if not (folder / ".lake/build/bin/nativeC").is_file():
        base.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryFile() as archive:
            subprocess.run(["git", "-C", args.repo, "archive", ISSUERS[role], "core"], stdout=archive, check=True)
            archive.seek(0)
            subprocess.run(["tar", "-xf", "-", "-C", base], stdin=archive, check=True)
        subprocess.run([args.lake, "build", "nativeC"], cwd=folder, check=True)
    return folder


def stage(directory, role):
    graph = load("source-graphs.json.gz")
    for name, blob in graph["roles"][role].items():
        file = directory / name
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(graph["git_blobs"][blob])
    return directory / "core/bench/slice-bound-sort"


def checked(args, out, study, role, direction, capture):
    selected = "historical" if role == "historical" else role
    sdk = core(args, selected)
    unit = out / ("words_" + direction + ".c" if role == "historical" else "body.c")
    if role == "historical" and study == "orientation":
        text = load("orientation-emitted.json.gz")["words_" + direction + ".c"]
        if capture:
            # This snapshot contains the emitted product. Observe only the word
            # consumed by its original reverse drain, after sort_clock_end.
            fold = re.compile(r"(s\d+) = \1 \* UINT64_C\(33\); goto L\d+;\n(L\d+: )(\1 = \1 \+ (s\d+);)")
            text, count = fold.subn(lambda m: m[0].replace(m[2] + m[3], m[2] + "sort_capture_word(" + m[4] + "); " + m[3]), text)
            if count != 1: raise ValueError("The retained orientation body must have one reverse output fold")
            text = '#include <stdbool.h>\n#include <stdint.h>\nextern bool sort_capture_word(uint64_t);\n' + text
        unit.write_text(text)
    else:
        graph_role = "initial" if role == "historical" else role
        port = stage(out / "project", graph_role)
        source = port / "probe.vive"
        text = source.read_text().replace("private record Ascending", DECL + "private record Ascending").replace(
            "  split.call sort_half<P> vec cut policy which else failed", WINDOW)
        if capture:
            text = text.replace("private record Ascending", "private foreign trusted nounwind proc capture c sort_capture_word in value:word ok = err =\n\nprivate record Ascending")
            text = text.replace("  mul h h 33", "  call capture value -> observed observed\nobserved:\n  mul h h 33")
        timed = port / "timed.vive"
        timed.write_text(text)
        with unit.open("wb") as output:
            subprocess.run([sdk / ".lake/build/bin/nativeC", "export", timed, "words_" + direction,
                            "vive_sort_case", "--trust-foreign-module", timed], stdout=output, check=True)
    obj = out / "body.o"
    subprocess.run([args.cc, *CFLAGS, "-std=c11", "-I", sdk / "runtime", "-c", unit, "-o", obj], check=True)
    return obj


def body(args, out, study, role, direction, capture):
    out.mkdir(parents=True, exist_ok=True)
    if role == "rust":
        src = HERE / "stock.rs"
        if capture:
            text = src.read_text().replace("    *out=values.into_iter()", "    for &word in values.iter().rev() {sort_capture_word(word);}\n    *out=values.into_iter()")
            src = out / "stock.rs"
            src.write_text('extern "C" { fn sort_capture_word(word:u64)->bool; }\n' + text)
        obj = out / ("words_" + direction + ".a")
        subprocess.run([args.rustc, *RFLAGS, "--cfg", "sort_window",
                        *(["--cfg", "descending"] if direction == "descending" else []), src, "-o", obj], check=True)
        return obj
    if role == "cpp":
        obj = out / "stock.o"
        subprocess.run([args.cxx, "-std=c++17", *CFLAGS, *(["-DSORT_DESCENDING"] if direction == "descending" else []),
                        *(["-DCAPTURE_WORDS"] if capture else []), "-c", HERE / "stock.cpp", "-o", obj], check=True)
        return obj
    return checked(args, out, study, role, direction, capture)


def products(args, study, role, direction, capture=False):
    name = "capture" if capture else "timed"
    out = args.cache / "products" / study / role / direction / name
    layouts = ("capture",) if capture else ("clock-first", "clock-padded")
    outputs = {layout: out / layout for layout in layouts}
    if all(p.is_file() for p in outputs.values()): return outputs
    obj = body(args, out, study, role, direction, capture)
    driver = out / "driver.o"
    subprocess.run([args.cc, "-std=c11", *CFLAGS, "-c", HERE / ("capture.c" if capture else "clock_host.c"),
                    "-o", driver], check=True)
    padding = out / "padding.o"
    if not capture:
        asm = out / "pad.S"
        asm.write_text('.text\n.balign 64\n.fill 521,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
        subprocess.run([args.cc, "-c", asm, "-o", padding], check=True)
    for layout, exe in outputs.items():
        objects = [driver, obj] if layout != "clock-padded" else [padding, driver, obj]
        subprocess.run([args.cxx if role == "cpp" else args.cc, *CFLAGS, *objects,
                        "-lm", "-ldl", "-pthread", "-o", exe], check=True)
    return outputs
