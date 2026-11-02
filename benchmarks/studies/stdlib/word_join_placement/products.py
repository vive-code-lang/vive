"""Build both placements of the original checked word join and its native controls."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get("VIVE_BENCH_CHECKOUT", HERE.parents[3])).resolve()
sys.path.insert(0, str(HERE.parents[3]))
from benchmarks.build import lake_for
from benchmarks.studies.core.footprints.objects import issuer_source
from benchmarks.studies.defradb.fifo_build import git_archive
from model import LAYOUTS, PINS, SHAPES, digest

FLAGS = ["-O3", "-march=x86-64-v3"]
PARAMETERS = "const vv_slice *restrict a0, const vv_slice *restrict a1, vv_buffer *restrict a2"


def source(args, revision):
    if args.sources:
        return args.sources / revision[:8] / "core"
    dest = args.cache / "applications" / revision
    if not dest.is_dir():
        git_archive(ROOT, revision, dest, "core/std", "core/runtime", "core/bench/slice-join")
    return dest / "core"


def issuer(args, name, revision):
    if name in args.issuers:
        supplied = args.issuers[name]
        if supplied.is_file():
            return supplied, source(args, revision) / "runtime"
        return supplied / ".lake/build/bin/nativeC", supplied / "runtime"
    core = issuer_source("word-join", revision, args.cache, ROOT)
    binary = core / ".lake/build/bin/nativeC"
    if not binary.exists():
        lake = lake_for(ROOT / "core", args.lake)
        subprocess.run([lake, "build", "nativeC"], cwd=core, check=True, stdout=sys.stderr,
                       env=os.environ | {"LEAN_NUM_THREADS": str(args.jobs)})
    return binary, core / "runtime"


def marked(body):
    # Bind the original producer's uniquely typed inner join after issuing the actual checked graph.
    pattern = r"^static inline bool (\w+)\(" + re.escape(PARAMETERS) + r"\);$"
    name, = re.findall(pattern, body, re.M)
    declaration = f"static inline bool {name}({PARAMETERS});"
    definition = f"static inline bool {name}({PARAMETERS}) {{"
    lines = body.splitlines(keepends=True)
    call, = [i for i, line in enumerate(lines) if name + "(" in line and not line.startswith("static inline bool ")]
    lines[call] = lines[call].replace(name + "(", "join_profiled(")
    worker = f"__attribute__((noinline)) bool join_work({PARAMETERS})"
    wrapper = ("extern void join_start(void),join_stop(void);\n" + worker + ";\n"
               + f"static inline bool join_profiled({PARAMETERS}) {{ join_start(); bool ok=join_work(a0,a1,a2); join_stop(); return ok; }}")
    return "".join(lines).replace(declaration, wrapper, 1).replace(definition, worker + " {", 1)


def body(args, role, core, binary, runtime, *, generic=False, library=None):
    dest = args.build / role
    dest.mkdir(parents=True, exist_ok=True)
    bench = core / "bench/slice-join"
    std = library or core / "std"
    if role in ("after", "stock", "scalar"):
        adapted = dest / "std"
        shutil.copytree(std, adapted, dirs_exist_ok=True)
        for file in adapted.rglob("*.vive"):
            text = file.read_text()
            if "import storage" in text:
                file.write_text("".join(line for line in text.splitlines(keepends=True) if line.strip() != "import storage"))
        if role == "scalar":
            subprocess.run(["patch", "--batch", "--silent", "-p1", "-i", HERE / "single-word.patch"],
                           cwd=adapted, check=True)
        std = adapted
    caller = dest / "caller.vive"
    template = (bench / "cost.vive.in").read_text()
    clone = (bench / "generic.vive.in").read_text() if generic else ""
    operation = "join_generic" if generic else "slice_join_words"
    caller.write_text(template.replace("@LIBRARY@", os.path.relpath(std / "slice_join.vive", dest))
                      .replace("@GENERIC@", clone).replace("@JOIN@", operation))
    generated = subprocess.check_output([binary, "export", caller, "measure_join", "vive_measure_join"],
                                        env=os.environ | {"VIVE_STDLIB": str(std), "LEAN_NUM_THREADS": "1"}, text=True)
    (dest / "unit.c").write_text(generated)
    compiled = dest / "profiled.c"
    compiled.write_text(marked(generated))
    obj = dest / "body.o"
    subprocess.run([args.cc, *FLAGS, "-std=c11", "-I", runtime, "-c", compiled, "-o", obj], check=True)
    return obj


def controls(args, bench):
    cpp = args.build / "cpp/body.o"
    rust = args.build / "rust/body.a"
    cpp.parent.mkdir(exist_ok=True)
    rust.parent.mkdir(exist_ok=True)
    subprocess.run([args.cxx, *FLAGS, "-std=c++17", "-c", bench / "cost.cpp", "-o", cpp], check=True)
    subprocess.run([args.rustc, "--edition=2021", "--crate-type=staticlib", "-C", "opt-level=3", "-C",
                    "target-cpu=x86-64-v3", "-C", "panic=abort", bench / "cost.rs", "-o", rust], check=True)
    return {"cpp": cpp, "rust": rust}


def verify(executable, names=SHAPES, sizes=("bounded", "original")):
    checks = {}
    for name in names:
        for size in sizes:
            shape = SHAPES[name][int(size == "original")]
            output, elapsed = map(int, subprocess.check_output([executable, *map(str, shape), "1"]).split())
            if output != digest(shape) or elapsed <= 0:
                raise ValueError((executable, name, shape, output, elapsed))
            checks[name + "/" + size] = output
    return checks


def build(args):
    args.build.mkdir(parents=True, exist_ok=True)
    current = source(args, PINS[args.edition if args.edition in ("initial", "dedicated") else "dedicated"])
    bench = current / "bench/slice-join"
    objects = controls(args, bench)
    if args.edition in ("frozen", "single-word-separator"):
        treatments = (("before", args.before_core), ("after", args.after_core)) if args.edition == "frozen" else (
            ("stock", args.after_core), ("scalar", args.after_core))
        for role, core in treatments:
            if not core:
                raise ValueError(f"provide the prepared Core issuer for {role}")
            objects[role] = body(args, role, current, core / ".lake/build/bin/nativeC", core / "runtime")
    else:
        prior = source(args, PINS["previous"])
        native, include = issuer(args, "previous", PINS["previous"])
        objects["previous"] = body(args, "previous", prior, native, include)
        native, include = issuer(args, args.edition, PINS[args.edition + "_issuer"])
        objects["bulk"] = body(args, "bulk", current, native, include)
    clock = args.build / "clock.o"
    subprocess.run([args.cc, *FLAGS, "-std=c11", "-c", bench / "cost.c", "-o", clock], check=True)
    spacing = args.build / "spacing.S"
    spacing.write_text(".text\n.p2align 4\n.fill 193,1,0x90\n.section .note.GNU-stack,\"\",@progbits\n")
    pad = spacing.with_suffix(".o")
    subprocess.run([args.cxx, "-c", spacing, "-o", pad], check=True)
    products = {}
    for role, obj in objects.items():
        variants = {}
        for layout in LAYOUTS:
            exe = args.build / role / layout
            subprocess.run([args.cxx, *FLAGS, clock, *([pad] if layout == "clock-padded" else []), obj,
                            "-lm", "-ldl", "-pthread", "-o", exe], check=True)
            symbols = subprocess.check_output(["nm", "-n", "-S", exe], text=True).splitlines()
            address, extent, _, _ = next(row.split() for row in symbols if row.endswith(" T join_work"))
            checks = verify(exe)
            variants[layout] = {"executable": str(exe), "worker_address": address, "worker_bytes": int(extent, 16),
                                "object_bytes": obj.stat().st_size, "checks": checks}
        if variants["clock-first"]["worker_address"] == variants["clock-padded"]["worker_address"]:
            raise ValueError(f"{role}: the two clock products have the same worker address")
        products[role] = variants
    roles = {"frozen": ("after", "before"), "single-word-separator": ("scalar", "stock")}
    candidate, baseline = roles.get(args.edition, ("bulk", "previous"))
    return {"edition": args.edition, "pins": PINS, "products": products,
            "comparison": {"candidate": candidate, "baselines": [baseline, "cpp", "rust"]},
            "clang": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
            "rust": subprocess.check_output([args.rustc, "--version"], text=True).strip()}
