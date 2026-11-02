#!/usr/bin/env python3
"""Measure the original Surface call, public-export and declaration-tool ELF products."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from benchmarks.studies.surface.artifacts.stage import (ROOT, PINS, SHARING, EXPORT_CORE, PUBLIC_GROUP, DEFERRED_GROUP,
                   DISPATCH_GROUP, PROVIDER_BEFORE, PROVIDER_AFTER, PROVIDER_FIXTURES, ensure_binaries, stage)


def output(*args):
    return subprocess.check_output([str(arg) for arg in args], text=True)


def elf(path):
    with path.open("rb") as stream:
        if stream.read(4) != b"\x7fELF":
            raise ValueError(f"{path} is not an ELF product")
    return path.stat().st_size


SHARING_CORES = ("b5df8260c36f9208b1617c1a51c9fc84aace0bed", "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd")


def sharing_products(report, compiler):
    rows = []
    emissions = []
    for entry in report["counts"]:
        count = entry["repeated_calls"]
        inputs = sorted(map(int, entry["cases"]))
        for strategy, stats in entry["strategies"].items():
            cell = dict(calls=count, strategy=strategy, compiler=compiler)
            emissions.append(dict(cell, surface_emission_seconds=stats["surface_emission_seconds"],
                                  core_c_emission_seconds=stats["core_c_emission_seconds"]))
            for opt, product in stats["native"].items():
                rows.append(dict(cell, optimization=opt, core_bytes=stats["core_bytes"],
                                 generated_c_bytes=stats["c_bytes"], object_bytes=product["object_bytes"],
                                 object_text_bytes=product["text_bytes"], linked_driver_bytes=product["driver_executable_bytes"],
                                 compile_seconds=product["compile_seconds"], qualified_inputs=inputs))
    return rows, emissions


def sharing_admissions(work, lane, compiler, counts, cores):
    controls = []
    programs = [(str(count), strategy) for count in counts for strategy in ("inline", "shared")]
    for sites, strategy in [*programs, ("capacity-32", "shared")]:
        relative = Path(lane)/sites/(strategy+".vive")
        historical = work/"historical"/relative
        before = work/"before"/relative
        after = work/"after"/relative
        if historical.read_bytes() != before.read_bytes() or before.read_bytes().removeprefix(b"import storage\n") != after.read_bytes():
            raise ValueError(f"The Core procedure bodies differ for {relative}")
        for role, source in (("before", after), ("after", before)):
            native = cores[role][1]/".lake/build/bin/nativeC"
            for command, argument in (("export", "vive_sharing"), ("reference", "0")):
                result = subprocess.run([native, command, source, "surface_export", argument], capture_output=True, text=True)
                controls.append(dict(compiler=compiler, calls=sites, strategy=strategy, core=role, command=command,
                                     exit_status=result.returncode, stdout_bytes=len(result.stdout.encode()),
                                     diagnostic=result.stderr.replace(str(source), "SOURCE").strip()))
    return controls


def call_sharing(sources, work, args):
    tree = sources / SHARING[:9]
    cores = {"historical": (SHARING, tree/"core")}
    if args.compare_core:
        before, after = args.compare_core
        cores["before"] = (SHARING_CORES[0], before.resolve())
        cores["after"] = (SHARING_CORES[1], after.resolve())
    producer = work/"call_sharing.py"
    patch = Path(__file__).with_name("call_sharing.patch")
    subprocess.run(["patch", "--silent", "--fuzz=0", "-o", producer, tree/"surface/tests/call_sharing.py", patch], check=True)
    counts = [1, 2, 4, 8] if args.full else [1, 8]
    results = {role:dict(core_revision=pin, rows=[], emissions=[], capacity_controls=[]) for role,(pin,_) in cores.items()}
    admissions = []
    for lane, cc in enumerate(args.cc):
        lane_name = str(lane)+"-"+Path(cc).name
        comparison = list(cores)[1:]
        roles = ["historical", *(reversed(comparison) if lane % 2 else comparison)]
        for role in roles:
            pin, core = cores[role]
            dest = work/role/lane_name
            report_path = dest.parent/(lane_name+".json")
            env = dict(os.environ, VIVE_SHARING_SOURCE=str(tree), VIVE_SHARING_CORE=str(core),
                       VIVE_SHARING_COUNTS=json.dumps(counts), VIVE_SHARING_SOURCE_REVISION=SHARING,
                       VIVE_SHARING_CORE_REVISION=pin, VIVE_SHARING_CORE_ROLE=role, VIVE_SHARING_BOUNDED=str(int(not args.full)))
            subprocess.run([sys.executable, "-I", "-S", producer, "--artifacts", dest, "--report", report_path,
                            "--cc", cc], env=env, check=True, stdout=sys.stderr)
            report = json.loads(report_path.read_text())
            rows, emissions = sharing_products(report, cc)
            results[role]["rows"].extend(rows)
            results[role]["emissions"].extend(emissions)
            results[role]["capacity_controls"].append(dict(compiler=cc, **report["capacity_control"]))
        if comparison:
            admissions.extend(sharing_admissions(work, lane_name, cc, counts, cores))
    historical = results.pop("historical")
    return dict(source_revision=SHARING, **historical, core_comparison=results, admission_controls=admissions)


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
    p.add_argument("study", choices=("call-sharing", "public-exports", "provider-tool"))
    p.add_argument("--history", action="store_true", help="read the separate archived measurements on any host")
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--sources", type=Path, help="prepared public source and Lean build cache")
    p.add_argument("--artifacts", type=Path, help="new directory for measured products and JSON")
    p.add_argument("--cc", action="append", help="call-sharing C compiler; repeat for multiple controls")
    p.add_argument("--full", action="store_true", help="call sharing: run all four original site counts")
    p.add_argument("--compare-core", nargs=2, type=Path, metavar=("BEFORE_CORE", "AFTER_CORE"),
                   help="call sharing: also run with the prepared b5df8260 and c6014b6e Core directories")
    p.add_argument("--clang", default="clang-18", help="public-export C compiler")
    p.add_argument("--lake", default="lake")
    a = p.parse_args()
    if a.history:
        record = json.loads((Path(__file__).resolve().parent / "history.json").read_text())[a.study]
        if a.study == "call-sharing":
            archive = json.loads((ROOT/record["source"]).read_text())
            counts = (1, 2, 4, 8) if a.full else (1, 8)
            record.update(classification="archived single-process phase times and ELF products", rows=[], emissions=[])
            for cc, report in archive["runs"].items():
                selected = dict(report, counts=[row for row in report["counts"] if row["repeated_calls"] in counts])
                rows, emissions = sharing_products(selected, cc)
                record["rows"].extend(rows)
                record["emissions"].extend(emissions)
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
