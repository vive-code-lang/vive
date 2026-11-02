#!/usr/bin/env python3
"""Measure the original Surface call, public-export and declaration-tool ELF products."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import sys
import tempfile

from stage import (ROOT, PINS, TARGETS, SHARING, EXPORT_CORE, PUBLIC_GROUP, DEFERRED_GROUP,
                   DISPATCH_GROUP, PROVIDER_BEFORE, PROVIDER_AFTER, PROVIDER_FIXTURES, stage)


def output(*args):
    return subprocess.check_output([str(arg) for arg in args], text=True)


def ensure_binaries(sources, study, lake):
    for pin in PINS[study]:
        targets = TARGETS.get(pin, [])
        core = sources / pin[:9] / "core"
        if any(not (core / ".lake/build/bin" / target).is_file() for target in targets):
            env = os.environ
            if targets == ["declarations"]:
                # The historical executable and its explicit library prerequisite share this import graph.
                env = {**env, "LEAN_NUM_THREADS": "1"}
                subprocess.run([lake, "build", "+Vive.Values.Declarations.Projection:c.o"],
                               cwd=core, env=env, check=True, stdout=sys.stderr)
            subprocess.run([lake, "build", *targets], cwd=core, env=env, check=True, stdout=sys.stderr)


def elf(path):
    with path.open("rb") as stream:
        if stream.read(4) != b"\x7fELF":
            raise ValueError(f"{path} is not an ELF product")
    return path.stat().st_size


def call_sharing(sources, work, args):
    tree = sources / SHARING[:9]
    original = runpy.run_path(str(tree / "surface/tests/call_sharing.py"))
    core = tree / "core"
    native = core / ".lake/build/bin/nativeC"
    driver = work / "driver.c"
    driver.write_text(original["DRIVER"])
    rows = []
    for count in (1, 8):
        fixture = work / f"calls-{count}.vive"
        fixture.write_text(original["source"](count))
        limit = original["LIMIT"]
        last = (limit - (81 * count * (count - 1) // 2 + 40 * count)) // (81 * count)
        values = sorted({0, 1, 2, 7, 100, last-1, last, last+1, 12345, limit, limit+1, 2**64-1})
        for calls in ("inline", "shared"):
            prefix = work / f"{count}-{calls}"
            program, c = prefix.with_suffix(".vive"), prefix.with_suffix(".c")
            output(sys.executable, tree/"surface/vive", "emit-core-export", fixture, "--entry", "solve",
                   "--calls", calls, "--output", program, "--map", prefix.with_suffix(".map.json"))
            c.write_text(output(native, "export", program, "surface_export", "vive_sharing"))
            for value in values:
                expected = original["expected"](count, value)
                result = json.loads(output(native, "reference", program, "surface_export", value))
                if result != ({"status":"ok", "result":expected["value"]} if expected["status"] == "ok"
                              else {"status":"err", "result":None}):
                    raise ValueError(f"reference disagreed on {count} {calls} {value}")
            for cc in args.cc:
                for optimization in ("O2", "Os"):
                    base = work / f"{count}-{calls}-{Path(cc).name}-{optimization}"
                    obj = base.with_suffix(".o")
                    flags = [cc, "-std=c11", "-"+optimization]
                    output(*flags, "-ffunction-sections", "-fdata-sections", "-I", core/"runtime",
                           "-c", c, "-o", obj)
                    output(*flags, "-Wl,--gc-sections", "-Wl,--build-id=none", "-s", obj, driver, "-o", base)
                    sections = output("size", "-A", "-d", obj)
                    text_bytes = sum(int(line.split()[1]) for line in sections.splitlines() if line.startswith(".text"))
                    for value in values:
                        if json.loads(output(base, value)) != original["expected"](count, value):
                            raise ValueError(f"common driver disagreed on {base.name} {value}")
                    rows.append(dict(calls=count, strategy=calls, compiler=cc, optimization=optimization,
                        core_bytes=program.stat().st_size, generated_c_bytes=c.stat().st_size,
                        object_bytes=elf(obj), object_text_bytes=text_bytes, linked_driver_bytes=elf(base),
                        qualified_inputs=values))
    return {"source_revision": SHARING, "rows": rows}


def check_export(library, cases):
    word = ctypes.c_uint64
    fn = ctypes.CDLL(str(library)).vive_export
    n = max(len(c["words"]) for c in cases)
    fn.restype = ctypes.c_bool
    fn.argtypes = [word] + [ctypes.POINTER(word)] * n
    for case in cases:
        result = [word(0xDEADBEEFF00DFADE) for _ in range(n)]
        ok = fn(case["input"], *[ctypes.byref(v) for v in result])
        values = [v.value for v in result]
        expected = case["words"] if case["ok"] else [0xDEADBEEFF00DFADE] * n
        if ok != case["ok"] or values != expected:
            raise ValueError(f'{library.name}: input {case["input"]} returned {ok}, {values}')
    return len(cases)


def exports(sources, work, args):
    core = sources / EXPORT_CORE[:9] / "core"
    tools = core / ".lake/build/bin"
    rows, controls = [], {}
    snapshots = [(PUBLIC_GROUP, "eager", ("separate", "group")),
                 (DEFERRED_GROUP, "deferred", ("separate", "group")),
                 (DISPATCH_GROUP, "dispatch-after", ("group",))]
    for pin, label, treatments in snapshots:
        tree = sources / pin[:9]
        front = tree / "surface/vive"
        corpus = tree / "surface/tests/export-groups"
        for family, module in [("plain", corpus/"program.vive"), ("modules", corpus/"modules/entry.vive")]:
            vectors = json.loads((module.parent/"cases.json").read_text())["cases"]
            entries = list(dict.fromkeys(v["entry"] for v in vectors))
            for calls in ("inline", "shared"):
                for treatment in treatments:
                    dest = work / f"{label}-{family}-{calls}-{treatment}"
                    dest.mkdir()
                    if treatment == "group":
                        exports_dir = dest/"exports"
                        output(sys.executable, front, "emit-core-exports", module, "--calls", calls,
                               "--output-dir", exports_dir, *[v for e in entries for v in ("--entry", e)])
                        manifest = json.loads((exports_dir/"manifest.json").read_text())
                        programs = {item["entry"]: exports_dir/item["core"] for item in manifest["entries"]}
                    else:
                        programs = {}
                        for entry in entries:
                            program = dest/(entry+".vive")
                            output(sys.executable, front, "emit-core-export", module, "--entry", entry, "--calls", calls,
                                   "--output", program, "--map", dest/(entry+".map.json"))
                            programs[entry] = program
                    for entry in entries:
                        program = programs[entry]
                        output(tools/"vive", "check", program)
                        c, obj, lib = [dest/(entry+ext) for ext in (".c", ".o", ".so")]
                        c.write_text(output(tools/"nativeC", "export", program, "surface_export", "vive_export"))
                        flags = [args.clang, "-std=c11", "-O2", "-fPIC", "-I", core/"runtime"]
                        output(*flags, "-c", c, "-o", obj)
                        output(*flags, "-shared", obj, "-o", lib)
                        tested = check_export(lib, [v for v in vectors if v["entry"] == entry])
                        key = (family, calls, entry)
                        witness = (c.read_bytes(), obj.read_bytes(), lib.read_bytes())
                        if key in controls and witness != controls[key]:
                            raise ValueError(f"entry artifact changed across grouped and separate public paths: {key}")
                        controls[key] = witness
                        rows.append(dict(frontend=label, source_revision=pin, family=family, calls=calls,
                            treatment=treatment, entry=entry, generated_c_bytes=c.stat().st_size,
                            object_bytes=elf(obj), shared_bytes=elf(lib), qualified_inputs=tested))
    return {"core_revision": EXPORT_CORE, "dispatch_before": PUBLIC_GROUP,
            "dispatch_after": DISPATCH_GROUP, "rows": rows}


def provider(sources, work, args):
    corpus = sources / PROVIDER_FIXTURES[:9]
    tasks = json.loads((corpus/"surface/authoring/provider-edits/tasks.json").read_text())
    observations, tools = {}, {}
    for label, pin in [("before", PROVIDER_BEFORE), ("after", PROVIDER_AFTER)]:
        program = sources/pin[:9]/"core/.lake/build/bin/declarations"
        text, data, bss = map(int, output("size", program).splitlines()[1].split()[:3])
        tools[label] = dict(revision=pin, executable_bytes=elf(program), elf_text_bytes=text,
                            elf_data_bytes=data, elf_bss_bytes=bss)
        for name, task in tasks.items():
            dest = work/name
            dest.mkdir(exist_ok=True)
            for src, filename in task["files"].items():
                shutil.copyfile(corpus/task["directory"]/src, dest/filename)
            query = dest/"provider.vive"
            interface = json.loads(output(program, query))
            if label == "before":
                observations[name] = interface
            else:
                if interface != observations[name]:
                    raise ValueError(f"{name}: common declaration interface changed")
                snapshot = json.loads(output(program, "--snapshot", query))
                sources_only = json.loads(output(program, "--sources", query))
                if snapshot["interface"] != interface or snapshot["sources"] != sources_only["sources"]:
                    raise ValueError(f"{name}: provider snapshot differed from the checked declaration and source queries")
                observations[name] = {"declarations_equal": True, "snapshot_sources": len(snapshot["sources"])}
    return {"tools": tools, "delta_bytes": tools["after"]["executable_bytes"] - tools["before"]["executable_bytes"],
            "qualification": observations, "fixture_revision": PROVIDER_FIXTURES}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", choices=list(PINS))
    p.add_argument("--history", action="store_true", help="read the separate archived measurements on any host")
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--sources", type=Path, help="prepared public source and Lean build cache")
    p.add_argument("--artifacts", type=Path, help="new directory for measured products and JSON")
    p.add_argument("--cc", action="append", help="call-sharing C compiler; repeat for multiple controls")
    p.add_argument("--clang", default="clang-18", help="public-export C compiler")
    p.add_argument("--lake", default="lake")
    a = p.parse_args()
    if a.history:
        record = json.loads((Path(__file__).resolve().parent / "history.json").read_text())[a.study]
        print(json.dumps(record, indent=2))
        return
    if platform.system() != "Linux":
        p.error("These original observers measure ELF products and GNU size sections on Linux.")
    a.cc = a.cc or [a.clang, "gcc"]
    with tempfile.TemporaryDirectory(prefix="vive-surface-artifacts-") as temp:
        folder = a.artifacts.resolve() if a.artifacts else Path(temp)/"measured"
        folder.mkdir(parents=True)
        sources = a.sources.resolve() if a.sources else Path(temp)/"sources"
        if any(not (sources/pin[:9]/"revision").is_file() for pin in PINS[a.study]):
            stage(a.repo, sources, [a.study])
        ensure_binaries(sources, a.study, a.lake)
        fn = {"call-sharing": call_sharing, "public-exports": exports, "provider-tool": provider}[a.study]
        report = {"study":a.study, "classification":"fresh Linux artifact measurement at original Git revisions",
                  "host":platform.platform(), "measurement":fn(sources, folder, a)}
        data = json.dumps(report, indent=2) + "\n"
        (folder/"report.json").write_text(data)
        print(data, end="")


if __name__ == "__main__":
    main()
