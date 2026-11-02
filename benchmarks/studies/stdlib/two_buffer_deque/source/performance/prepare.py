"""Stage matched source and build products. Run only in an admitted host window."""
import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import sys

from journal import run, utc

HERE = Path(__file__).resolve().parent
ARMS = ("two", "ring", "rust", "cpp")
CFLAGS = ["-O2", "-std=c11", "-DVIVE_OBSERVE=0"]
SAN = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
WORDS_OBSERVE = """private proc observe in item:word h:word ok h err h
  mul h h 33
  add h h item
  drop item
  return ok
end
"""
OWNERS_OBSERVE = """private proc observe in item:owner h:word ok h err h
  locals first:word other:word
  owner.load first item 0 else held
  owner.load other item 1 else held
  drop item
  mul h h 33
  add h h first
  mul h h 33
  add h h other
  return ok
held:
  drop item
  return err
end
"""
SHAPE_TWO = """
# Untimed observation accessor in a private copy only.
proc perf_shape<T> in q:TwoDeque<T> a?:word b?:word ca?:word cb?:word ok q a b ca cb err q
  locals front:Vector<T> back:Vector<T> size:word
  unpack q front back size
  buffer.len a front
  buffer.len b back
  buffer.capacity ca front
  buffer.capacity cb back
  pack q front back size
  return ok
end
"""
SHAPE_RING = """
# Untimed observation accessor in a private copy only.
proc perf_shape<T> in q:Deque<T> a?:word b?:word ca?:word cb?:word ok q a b ca cb err q
  locals cells:slots<T> head:word
  unpack q cells head
  slots.len a cells
  slots.capacity ca cells
  set b 0
  set cb 0
  pack q cells head
  return ok
end
"""
AUDIT_PROCS = """
private proc q_probe<T> in q:Queue<T> phase:word ok q phase err q phase
  locals a:word b:word ca:word cb:word magic:word marker:owner
  call perf_shape<T> q a b ca cb else refused
  set magic 1296389185
  owner.from marker magic phase ca cb a b else refused
  drop marker
  return ok
refused:
  return err
end
private proc audit_closed in phase:word ok phase err phase
  locals magic:word zero:word marker:owner
  set magic 1296389185
  set zero 0
  owner.from marker magic phase zero zero zero zero else refused
  drop marker
  return ok
refused:
  return err
end
"""


def client(kind, audit):
    typ = "word" if kind == "words" else "owner"
    text = (HERE / "client.vive.in").read_text()
    values = {"TYPE": typ, "OBSERVE": WORDS_OBSERVE if kind == "words" else OWNERS_OBSERVE,
              "MAKE": "  set item i" if kind == "words" else
                      "  xor other i 90\n  owner.from item i other else close_failure",
              "AUDIT_PROCS": AUDIT_PROCS if audit else "",
              "AUDIT_LOCALS": "phase:word" if audit else ""}
    for key, phase, failure in (("INIT", 0, "close_failure"),
                                ("BEFORE_PUSH", 1, "held"), ("AFTER_PUSH", 2, "close_failure"),
                                ("BEFORE_POP", 3, "close_failure"), ("AFTER_POP", 4, "held"),
                                ("AFTER_EMPTY", 4, "close_failure"), ("BEFORE_CLOSE", 5, "close_failure")):
        values[key] = (f"  set phase {phase}\n  call q_probe<{typ}> q phase else {failure}" if audit else "")
    values["CLOSED"] = "  set phase 6\n  call audit_closed phase else refused" if audit else ""
    for key, value in values.items():
        text = text.replace(f"!{key}!", value)
    return text


def main(argv=None):
    started = utc()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, required=True)
    parser.add_argument("--native-c", type=Path, default=os.environ.get("VIVE_NATIVE_C"))
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--source-revision", required=True)
    args = parser.parse_args(argv)
    core, out = args.core.resolve(), args.out.resolve()
    native = (args.native_c or core / ".lake/build/bin/nativeC").resolve()
    out.mkdir(parents=True, exist_ok=False)
    journal = out / "commands.jsonl"
    cc, cxx, rust = (os.environ.get(k, v) for k, v in
                     (("CC", "clang"), ("CXX", "clang++"), ("RUSTC", "rustc")))
    (out / "inputs").mkdir()
    for path in HERE.iterdir():
        if path.is_file():
            shutil.copy2(path, out / "inputs" / path.name)
    shutil.copy2(HERE.parent / "deque.vive", out / "inputs/deque-original.vive")
    shutil.copytree(core / "runtime", out / "runtime")
    library = (HERE.parent / "deque.vive").read_text().splitlines()
    # Relocate only the two imports. Keep the implementation's remaining lines.
    for i, line in enumerate(library):
        if line.startswith("import "):
            library[i] = "import std/" + Path(line.split()[1]).name
    for audit in (False, True):
        tree = out / ("audit-source" if audit else "source")
        tree.mkdir()
        shutil.copytree(core / "std", tree / "std")
        (tree / "two-deque.vive").write_text("\n".join(library) + "\n" + (SHAPE_TWO if audit else ""))
        if audit:
            with (tree / "std/owned_deque.vive").open("a") as f:
                f.write(SHAPE_RING)
        for arm in ("two", "ring"):
            directory = tree / "arms" / arm
            directory.mkdir(parents=True)
            shutil.copy2(HERE / f"api-{arm}.vive", directory / "api.vive")
            shutil.copy2(HERE / "pattern.vive", directory / "pattern.vive")
            for kind in ("words", "owners"):
                (directory / f"{kind}.vive").write_text(client(kind, audit))
    flags = ["-O2"]
    rust_flags = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=2", "-Cpanic=abort"]
    # Controls are compiled once; their two entry points share the same program.
    for audit in (False, True):
        tag = "-audit" if audit else ""
        run(journal, [cxx, *flags, "-std=c++20", *(["-DPERF_AUDIT"] if audit else []),
                      "-c", out / "inputs/controls.cpp", "-o", out / f"cpp{tag}.o"])
        run(journal, [rust, *rust_flags, *(["--cfg", "perf_audit"] if audit else []),
                      out / "inputs/controls.rs", "-o", out / f"rust{tag}.a"])
    run(journal, [cxx, *flags, "-std=c++20", *SAN, "-c", out / "inputs/controls.cpp", "-o", out / "cpp-san.o"])
    links = ["-pthread", "-lm"] + (["-ldl"] if platform.system() == "Linux" else [])
    for kind in ("words", "owners"):
        for arm in ARMS:
            kernel = "vive_deque" if arm in ("two", "ring") else f"run_{kind}"
            if arm in ("two", "ring"):
                for audit in (False, True):
                    tag = "-audit" if audit else ""
                    tree = out / ("audit-source" if audit else "source")
                    source = tree / "arms" / arm / f"{kind}.vive"
                    unit = out / f"{kind}-{arm}{tag}.c"
                    unit.write_text(run(journal, [native, "export", source, "deque_run", kernel], cwd=core).stdout)
                    compile_source = unit
                    if audit:
                        compile_source = out / f"{kind}-{arm}-hook.c"
                        compile_source.write_text('#include "inputs/native-hooks.h"\n' + f'#include "{unit.name}"\n')
                    run(journal, [cc, *CFLAGS, "-I", out / "runtime", "-c", compile_source,
                                  "-o", out / f"{kind}-{arm}{tag}.o"])
                run(journal, [cc, *CFLAGS, *SAN, "-I", out / "runtime", "-c", out / f"{kind}-{arm}.c",
                              "-o", out / f"{kind}-{arm}-san.o"])
                run(journal, [cc, *CFLAGS, "-I", out / "runtime", "-S", out / f"{kind}-{arm}.c",
                              "-o", out / f"{kind}-{arm}.s"])
            for profile in ("", "-audit", "-san"):
                if arm == "rust" and profile == "-san":
                    continue  # Stable Rust ASan is not claimed.
                audit, sanitize = profile == "-audit", profile == "-san"
                driver = "audit.c" if audit else "driver.c"
                obj = out / f"{kind}-{arm}{profile}-driver.o"
                extra = (["-DARM_TWO"] if arm == "two" else []) + (SAN if sanitize else [])
                run(journal, [cc, *CFLAGS, *extra, "-DKERNEL=" + kernel, "-c", out / "inputs" / driver, "-o", obj])
                library_obj = (out / f"{kind}-{arm}{profile}.o" if arm in ("two", "ring") else
                               out / (f"rust{profile}.a" if arm == "rust" else f"cpp{profile}.o"))
                run(journal, [cxx if arm == "cpp" else cc, *(SAN if sanitize else []), obj, library_obj,
                              *links, "-o", out / f"{kind}-{arm}{profile}"])
    metadata = dict(status="built-not-checked", start_utc=started, end_utc=utc(), pid=os.getpid(),
                    argv=sys.argv, cwd=str(Path.cwd()), core=str(core), native_c=str(native),
                    source_revision=args.source_revision, flags=CFLAGS, rust_flags=rust_flags,
                    platform=platform.platform(), libc=platform.libc_ver(), arms=ARMS, source=str(HERE.parent / "deque.vive"),
                    controls_input="parent-extracted c464 compare-fifo; modes0-3 retained, modes4-5 added",
                    sanitizer_scope="Vive two/ring and C++; stable Rust control ordinary only")
    for name, tool in (("cc", cc), ("cxx", cxx), ("rustc", rust)):
        metadata[name] = run(journal, [tool, "--version"]).stdout
    (out / "environment.json").write_text(json.dumps(metadata, indent=2) + "\n")


if __name__ == "__main__":
    main()
