"""Build and compare release artifacts for ordered collection workloads."""
import json
import os
from pathlib import Path
import subprocess


core = Path(__file__).resolve().parents[2]


def build(issuer, out, operation, shapes, digest, stage, seed, region, families=("map","set"),
          *, source_core=None, revisions=None):
    out.mkdir()
    source_core = source_core or core
    fixtures = source_core / "bench/btree-order"
    bins = issuer / ".lake/build/bin"
    cc = os.environ["CC"]
    cxx = os.environ.get("CXX", "clang++-18")
    rust = os.environ["RUSTC"]
    flags = ["-O3", "-march=x86-64-v3"]
    layouts = ("clock-first", "clock-padded")
    cases = {f"{kind}-{name}": (*args, index)
             for index, kind in enumerate(families)
             for name, args in shapes.items()}
    def run(args):
        return subprocess.run(args, text=True, capture_output=True, check=True).stdout

    def save(name, data):
        (out / f"{name}.json").write_text(json.dumps(data, indent=2) + "\n")

    driver = out / "driver.o"
    names = [f"-Dvive_measure_{old}=vive_measure_{new}" for old,new in zip(("map","set"),families,strict=True) if old!=new]
    run([cc, *flags, *names, "-std=c11", "-c", fixtures.parent / "btree-retain/cost.c", "-o", driver])
    (out / "padding.S").write_text(".text\n.balign 64\n.fill 521,1,0x90\n.section .note.GNU-stack,\"\",@progbits\n")
    run([cc, "-c", out / "padding.S", "-o", out / "padding.o"])
    source = fixtures / f"{operation}_cost.vive"
    vive_path = out / "vive"
    vive_path.mkdir()
    frontend = run([bins / "vive", "check", source]).strip()
    vive_objects = []
    for kind in families:
        unit = vive_path / f"{kind}.c"
        unit.write_text(run([bins / "nativeC", "export", source, f"{operation}_word_{kind}",
                             f"vive_measure_{kind}", "--trust-foreign-module", source]))
        target = unit.with_suffix(".o")
        run([cc, *flags, "-std=c11", "-I", source_core / "runtime", "-c", unit, "-o", target])
        vive_objects.append(target)
    hooks = vive_path / "hooks.c"
    hooks.write_text("""#include <stdbool.h>
#include <stdint.h>
extern void tree_start(void), tree_stop(void);
bool BULK_clock_begin(uint64_t mark) { (void)mark; tree_start(); return true; }
bool BULK_clock_end(uint64_t mark) { (void)mark; tree_stop(); return true; }
    """.replace("BULK", operation))
    run([cc, *flags, "-c", hooks, "-o", hooks.with_suffix(".o")])
    vive_objects.append(hooks.with_suffix(".o"))
    rust_path = out / "rust"
    rust_path.mkdir()
    rustlib = rust_path / "body.a"
    run([rust, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
         "-Ctarget-cpu=x86-64-v3", fixtures / f"{operation}_cost.rs", "-o", rustlib])
    cpp_path = out / "cpp"
    cpp_path.mkdir()
    cpp_obj = cpp_path / "body.o"
    run([cxx, *flags, "-std=c++20", "-c", fixtures / f"{operation}_cost.cpp", "-o", cpp_obj])
    subjects, bindings, controls = {}, {}, {}
    for role, objects in (("vive", vive_objects), ("rust", [rustlib]), ("cpp", [cpp_obj])):
        addresses = set()
        for layout in layouts:
            exe = out / role / layout
            link = [cxx, *flags, *([out/"padding.o"] if layout == "clock-padded" else []),
                    driver, *objects, "-ldl", "-lm", "-pthread", "-o", exe]
            run(link)
            key = role + "/" + layout
            symbols = [line for line in run(["nm", "-n", exe]).splitlines() if line.endswith(" T vive_measure_"+families[0])]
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
        seed=seed, min_pilot_service_ns=30000000, stage=stage+"-clock", samples=stage+"-samples",
        region=region))
    save("digests", {str(i): digest(*args) for i, args in enumerate(cases.values())})
    save("subjects", subjects)
    save("bindings", bindings)
    save("controls", controls)
    source_revision, issuer_revision = revisions or (
        run(["git", "-C", source_core, "rev-parse", "HEAD"]).strip(),
        run(["git", "-C", issuer, "rev-parse", "HEAD"]).strip())
    save("profile", dict(source=source_revision, issuer=issuer_revision,
                         rust=run([rust, "--version"]).strip(), clang=run([cc, "--version"]).splitlines()[0],
                         cpp=run([cxx, "--version"]).splitlines()[0], frontend=frontend))
    print(len(controls), f"complete Rust, Vive and C++ {operation} controls")
