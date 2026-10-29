"""Build the checked split and the Rust and C++ ordered-container controls."""
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
core = here.parents[1]
issuer, out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer / ".lake/build/bin"
cc = os.environ["CC"]
cxx = os.environ.get("CXX", "clang++-18")
rust = os.environ["RUSTC"]
flags = ["-O3", "-march=x86-64-v3"]
layouts = ("clock-first", "clock-padded")
shapes = {
    "empty": (0, 0, 0),
    "small-middle": (32, 32, 0),
    "all-upper": (16384, 0, 1),
    "all-lower": (16384, 32768, 0),
    "one-lower": (16384, 2, 2),
    "half-mixed": (16384, 16384, 2),
    "quarter-large": (65536, 32768, 0),
}
cases = {f"{kind}-{name}": (*args, index)
         for index, kind in enumerate(("map", "set"))
         for name, args in shapes.items()}

def run(args):
    return subprocess.run(args, text=True, capture_output=True, check=True).stdout

def save(name, data):
    (out / f"{name}.json").write_text(json.dumps(data, indent=2) + "\n")

def digest(n, q, _shape, which):
    h = 7
    def fold(value):
        nonlocal h
        h = (h * 33 + value) % (1 << 64)
    for upper in (False, True):
        if upper:
            fold(0xfeed)
        for k in range(1, 2*n, 2):
            if (k >= q) == upper:
                fold(k)
                if not which:
                    fold(k + 2_000_000)
    return h

driver = out / "driver.o"
run([cc, *flags, "-std=c11", "-c", here.parent / "btree-retain/cost.c", "-o", driver])
(out / "padding.S").write_text(".text\n.balign 64\n.fill 521,1,0x90\n.section .note.GNU-stack,\"\",@progbits\n")
run([cc, "-c", out / "padding.S", "-o", out / "padding.o"])
source = here / "split_cost.vive"
vive_path = out / "vive"
vive_path.mkdir()
frontend = run([bins / "vive", "check", source]).strip()
vive_objects = []
for kind in ("map", "set"):
    unit = vive_path / f"{kind}.c"
    unit.write_text(run([bins / "nativeC", "export", source, f"split_word_{kind}",
                         f"vive_measure_{kind}", "--trust-foreign-module", source]))
    target = unit.with_suffix(".o")
    run([cc, *flags, "-std=c11", "-I", core / "runtime", "-c", unit, "-o", target])
    vive_objects.append(target)
hooks = vive_path / "hooks.c"
hooks.write_text("""#include <stdbool.h>
#include <stdint.h>
extern void tree_start(void), tree_stop(void);
bool split_clock_begin(uint64_t mark) { (void)mark; tree_start(); return true; }
bool split_clock_end(uint64_t mark) { (void)mark; tree_stop(); return true; }
""")
run([cc, *flags, "-c", hooks, "-o", hooks.with_suffix(".o")])
vive_objects.append(hooks.with_suffix(".o"))
rust_path = out / "rust"
rust_path.mkdir()
rustlib = rust_path / "body.a"
run([rust, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
     "-Ctarget-cpu=x86-64-v3", here / "split_cost.rs", "-o", rustlib])
cpp_path = out / "cpp"
cpp_path.mkdir()
cpp_obj = cpp_path / "body.o"
run([cxx, *flags, "-std=c++20", "-c", here / "split_cost.cpp", "-o", cpp_obj])
subjects, bindings, controls = {}, {}, {}
for role, objects in (("vive", vive_objects), ("rust", [rustlib]), ("cpp", [cpp_obj])):
    addresses = set()
    for layout in layouts:
        exe = out / role / layout
        link = [cxx, *flags, *([out/"padding.o"] if layout == "clock-padded" else []),
                driver, *objects, "-ldl", "-lm", "-pthread", "-o", exe]
        run(link)
        key = role + "/" + layout
        symbols = [line for line in run(["nm", "-n", exe]).splitlines() if line.endswith(" T vive_measure_map")]
        addresses.add(symbols[0])
        subjects[key] = str(exe)
        bindings[key] = dict(link=list(map(str, link)), entry=symbols[0])
        for label, args in cases.items():
            result, ns = map(int, run([exe, *map(str, args), "1"]).split())
            assert result == digest(*args) and ns > 0, (key, label, result, digest(*args))
            controls[key + "/" + label] = [result, ns]
    assert len(addresses) == 2
save("clock-config", dict(candidate="vive", baselines=["rust", "cpp"], layouts=layouts,
    labels=list(cases), case_sizes=[args[0] for args in cases.values()], case_args=list(cases.values()),
    seed=80741, min_pilot_service_ns=30000000, stage="split-off-clock", samples="split-off-samples",
    region="Split one ordered map or set at a borrowed key, leaving both independent trees. Setup and complete ordered readback are outside the clock."))
save("digests", {str(i): digest(*args) for i, args in enumerate(cases.values())})
save("subjects", subjects)
save("bindings", bindings)
save("controls", controls)
save("profile", dict(source=run(["git", "-C", core, "rev-parse", "HEAD"]).strip(),
                     issuer=run(["git", "-C", issuer, "rev-parse", "HEAD"]).strip(),
                     rust=run([rust, "--version"]).strip(), clang=run([cc, "--version"]).splitlines()[0],
                     cpp=run([cxx, "--version"]).splitlines()[0], frontend=frontend))
print(len(controls), "complete Rust, Vive and C++ split controls")
