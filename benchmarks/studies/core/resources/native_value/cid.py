#!/usr/bin/env python3
"""Compare the original Rust CID reader with checked out parameters, value returns and generated declarations."""
import argparse
from collections import defaultdict
import gzip
import itertools
import json
import os
from pathlib import Path
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile

from issuers import DEFAULT, HERE, PINS, ROOT, application, compiler_root, prepare

sys.path.insert(0, str(ROOT))
from benchmarks.measure import median_interval

HISTORIES = {
    "genuine": (2, 2048, 350000),
    "statuses": (7, 512, 90000),
    "all": (31088, 1, 16),
}
READERS = HERE / "reader"


def execute(argv, *, cwd=None, env=None):
    proc = subprocess.run(argv, cwd=cwd, env=env, text=True, capture_output=True)
    if proc.returncode:
        raise RuntimeError(f"{' '.join(map(str, argv))}\n{(proc.stdout + proc.stderr)[-3000:]}")
    return proc.stdout


def footprints(path):
    rows = execute(["size", "-A", path]).splitlines()
    return {"file_bytes": path.stat().st_size,
            "text_bytes": sum(int(row.split()[1]) for row in rows if row.split()[:1] == [".text"])}


def emit(binary, runtime, app, out, abi, *, bindings=False, unified=False, cc="clang-18", opt="O3"):
    out.mkdir(parents=True, exist_ok=True)
    source = app / "ports/defradb/cid_parse/decode.vive"
    if unified:
        adapted = out / "decode.vive"
        adapted.write_text("".join(line for line in source.read_text().splitlines(keepends=True) if line.strip() != "import storage"))
        source = adapted
    argv = [binary, "export-many", *(["--rust-bindings"] if bindings else []), source, out, "decode", "vive_cid_parse"]
    if abi == "value":
        argv.extend(["--value-root", "vive_cid_parse"])
    execute(argv, env=os.environ | {"LEAN_NUM_THREADS": "1", "VIVE_STDLIB": str(app / "core/std")})
    unit = out / "vive_cid_parse.c"
    obj = out / "vive_cid_parse.o"
    execute([cc, "-std=c11", "-" + opt, "-fPIC", "-I", runtime, "-c", unit, "-o", obj])
    return obj


def cargo_build(args, project, target, subcommand):
    cargo = Path(shutil.which(str(args.cargo)) or args.cargo).resolve()
    env = os.environ | {"CARGO_TARGET_DIR": str(target), "CARGO_BUILD_JOBS": str(args.jobs)}
    rustc = cargo.parent / "rustc"
    if rustc.exists():
        env["RUSTC"] = str(rustc)
    command = [cargo, subcommand, "--release", "--locked"]
    if args.vendor:
        command.extend(["--offline", "--config", 'source.crates-io.replace-with="vendored-sources"',
                        "--config", 'source.vendored-sources.directory=' + json.dumps(str(args.vendor.resolve()))])
    return command, env


def bindgen(args, work, header):
    project = HERE / "bindgen"
    command, env = cargo_build(args, project, work / "bindgen-target", "run")
    destination = work / "raw-ffi.rs"
    command.extend(["--", header, "vive_cid_parse", destination])
    execute(command, cwd=project, env=env)
    return destination


def install_reader(args, project, target, dest, *, adapter=None, generated=None, obj=None, value=False):
    source = project / "src"
    source.mkdir(parents=True, exist_ok=True)
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(READERS / name, project / name)
    shutil.copyfile(READERS / "main.rs", source / "main.rs")
    shutil.copyfile(READERS / "pointer.rs", source / "pointer.rs")
    if adapter:
        shutil.copyfile(adapter, source / "value.rs")
    if generated:
        shutil.copyfile(generated, source / "ffi.rs")

    command, env = cargo_build(args, project, target, "rustc")
    if obj is None:
        command.extend(["--features", "upstream"])
    elif value:
        command.extend(["--features", "value"])
    command.extend(["--", "-C", "linker=" + args.cc])
    if obj:
        command.extend(["-C", "link-arg=" + str(obj)])
    execute(command, cwd=project, env=env)
    shutil.copy2(target / "release/value-result-cid-reader", dest)
    return footprints(dest)


def build(args, work, app):
    issuers = prepare(args.compilers.resolve(), args.jobs, args.base_source)
    bins = work / "bin"
    bins.mkdir(exist_ok=True)
    project, target = work / "reader", work / "cargo-target"
    metadata = {}

    def link(name, obj=None, adapter=None, generated=None, value=False):
        elf = bins / name
        meta = {"reader": install_reader(args, project, target, elf, adapter=adapter,
                                          generated=generated, obj=obj, value=value)}
        if obj:
            meta["object"] = footprints(obj)
            meta["emitted_c_bytes"] = obj.with_suffix(".c").stat().st_size
        metadata[name] = meta

    if args.mode == "value":
        link("upstream")
        candidates = {"original": (issuers["value"], issuers["value"].parent / "runtime", False)}
        for role, core in (("before", args.before_core), ("after", args.after_core)):
            if core:
                core = core.resolve()
                candidates[role] = (core / ".lake/build/bin/nativeC", core / "runtime", role == "after")
        for role, (binary, runtime, unified) in candidates.items():
            for abi in ("pointer", "value"):
                name = abi if role == "original" else role + "-" + abi
                obj = emit(binary, runtime, app, work / "providers" / name, abi, unified=unified, cc=args.cc)
                link(name, obj, READERS / "value.rs" if abi == "value" else None, value=abi == "value")
    else:
        manual = work / "manual.rs"
        if args.manual_binding:
            shutil.copyfile(args.manual_binding, manual)
        else:
            manual.write_bytes(subprocess.check_output(["git", "show", PINS["manual_binding"] + ":ports/defradb/cid_parse/binding.rs"], cwd=ROOT))
        binary = issuers["binding"]
        for opt in ("O2", "O3"):
            output = work / "providers" / opt
            obj = emit(binary, binary.parent / "runtime", app, output, "value", bindings=True, cc=args.cc, opt=opt)
            library = output / "libvive_cid_parse.a"
            execute(["ar", "rcs", library, obj])
            # The installed O2 archive and the raw O3 object preserve their original link forms.
            link_object = library if opt == "O2" else obj
            for role, adapter in (("manual", manual), ("generated", READERS / "generated.rs")):
                name = role + "-" + opt
                elf = bins / name
                metadata[name] = {"reader": install_reader(args, project, target, elf, adapter=adapter,
                    generated=output / "vive_cid_parse.rs", obj=link_object, value=True),
                    "object": footprints(obj), "emitted_c_bytes": obj.with_suffix(".c").stat().st_size,
                    "rust_declaration_bytes": (output / "vive_cid_parse.rs").stat().st_size}
            name = "installed" if opt == "O2" else "raw"
            adapter = READERS / ("generated.rs" if opt == "O2" else "raw.rs")
            declarations = output / "vive_cid_parse.rs" if opt == "O2" else bindgen(args, work, output / "vive_cid_parse.h")
            metadata[name] = {"reader": install_reader(args, project, target, bins / name, adapter=adapter,
                generated=declarations, obj=link_object, value=True), "object": footprints(obj),
                "rust_declaration_bytes": declarations.stat().st_size}
    (work / "build.json").write_text(json.dumps(metadata, indent=2) + "\n")
    return metadata


def inputs(out, original):
    data = {"genuine": HERE / "fixtures/genuine.tsv", "statuses": HERE / "fixtures/status.tsv"}
    lines = gzip.decompress((HERE / "fixtures/extended.tsv.gz").read_bytes()).splitlines(keepends=True)
    if not original:
        lines = [lines[i * len(lines) // 512] for i in range(512)]
    path = out / "extended.tsv"
    path.write_bytes(b"".join(lines))
    data["all"] = path
    return data


def read_window(binary, path, repeats):
    calls, answer, wall, cpu = map(int, execute([binary, "time", path, str(repeats)]).split())
    return {"calls": calls, "answer": answer, "wall_ns": wall, "cpu_ns": cpu}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("value", "binding"))
    p.add_argument("--pointer-control", action="store_true", help="expose the emitted value body through the original pointer ABI")
    p.add_argument("--compilers", type=Path, default=DEFAULT)
    p.add_argument("--base-source", type=Path)
    p.add_argument("--application", type=Path)
    p.add_argument("--manual-binding", type=Path)
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path, default=ROOT / "core")
    p.add_argument("--cargo", default="cargo")
    p.add_argument("--vendor", type=Path)
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--original", action="store_true")
    p.add_argument("--blocks", type=int, default=6)
    p.add_argument("--seed", type=int, default=20261102)
    p.add_argument("--events", choices=("time", "instructions", "all", "check"), default="time")
    p.add_argument("--built", type=Path)
    p.add_argument("--out", type=Path, default=Path(tempfile.gettempdir()) / "vive-value-cid")
    args = p.parse_args()
    work = args.out.resolve()
    work.mkdir(parents=True, exist_ok=True)
    built = args.built.resolve() if args.built else work / "build"
    actual_issuer = compiler_root(args.compilers, args.base_source)
    if actual_issuer != args.compilers:
        args.compilers = actual_issuer
        if not args.built:
            built = work / "source-reissues" / "native-value" / "build"
    if args.built:
        metadata = json.loads((built / "build.json").read_text())
    else:
        built.mkdir(parents=True, exist_ok=True)
        metadata = build(args, built, application(work, args.application))
    binaries = {role: built / "bin" / role for role in metadata}
    if args.pointer_control:
        if args.mode != "value":
            p.error("--pointer-control uses the checked value and pointer readers")
        value = "after-value" if args.after_core else "value"
        pointer = "after-pointer" if args.after_core else "pointer"
        runtime = (args.after_core / "runtime" if args.after_core else args.compilers / "value/runtime")
        metadata = {role: metadata[role] for role in ("upstream", pointer, value)}
        for role, flags in (("bridge-pointer", []), ("bridge-inline", ["-DVIVE_INLINE_BODY"])):
            obj = work / (role + ".o")
            execute([args.cc, "-O3", "-fPIC", *flags, "-I", runtime, "-I", built / "providers" / value,
                     "-c", HERE / "pointer_control.c", "-o", obj])
            elf = work / role
            reader = install_reader(args, work / "bridge-project", built / "cargo-target", elf, obj=obj)
            metadata[role] = {"reader": reader, "object": footprints(obj)}
            binaries[role] = elf
    roles = list(metadata)
    data = inputs(work, args.original)
    result = {"mode": args.mode, "original": args.original, "seed": args.seed,
              "artifacts": metadata, "checks": {}, "counts": [], "cohorts": {}}
    reference = json.loads(gzip.decompress((HERE / "history/cid-observations.json.gz").read_bytes()))
    for name, path in data.items():
        checks = {role: execute([binaries[role], "check", path]).strip() for role in roles}
        if len(set(checks.values())) != 1:
            raise ValueError(f"Rust CID check disagrees for {name}")
        if args.original and name == "all" and next(iter(checks.values())) != "31088 3205 27883":
            raise ValueError("The original genuine/error partition changed")
        result["checks"][name] = checks
        if args.events in ("instructions", "all"):
            repeats = HISTORIES[name][1] if args.original else {"genuine":64, "statuses":64, "all":1}[name]
            for role in roles:
                profile = work / (name + "-" + role + ".callgrind")
                cmd = ["valgrind", "--tool=callgrind", "--quiet", "--collect-atstart=no", "--toggle-collect=cid_reader_window",
                       "--callgrind-out-file=" + str(profile), binaries[role], "read", path, str(repeats)]
                calls, answer, wall, cpu = map(int, execute(cmd).split())
                count = int(re.search(r"^summary: (\d+)$", profile.read_text(), re.M)[1])
                row = {"history":name, "role":role, "calls":calls, "answer":answer, "guest_instructions":count}
                if args.original and role in reference["value_return"][name]["counts"]:
                    row["original_instructions"] = reference["value_return"][name]["counts"][role]["Ir"]
                if args.original and name in reference["raw_installed"].get(role, {}):
                    row["original_instructions"] = reference["raw_installed"][role][name]
                if args.original and role in reference["manual_generated_o2_o3"]:
                    row["original_instructions"] = reference["manual_generated_o2_o3"][role][name]
                result["counts"].append(row)

    if args.events in ("time", "all"):
        rng = random.Random(args.seed)
        groups = {"original": ["upstream", "pointer", "value"]} if args.mode == "value" else {"binding": roles}
        if args.mode == "value" and any(role.startswith(("before-", "after-")) for role in roles):
            groups["frozen"] = ["upstream", *[role for role in roles if role.startswith(("before-", "after-"))]]
        if args.pointer_control:
            groups = {"pointer-control": roles}
        for group, arms in groups.items():
            result["cohorts"][group] = {}
            for name, path in data.items():
                repetitions = HISTORIES[name][2] if args.original else {"genuine":12000, "statuses":3000, "all":8}[name]
                orders = list(itertools.permutations(arms)) if group == "original" else []
                rng.shuffle(orders)
                attempts, accepted = [], []
                for block in range(args.blocks):
                    order = list(orders[block % len(orders)]) if orders else rng.sample(arms, len(arms))
                    for _ in range(12):
                        rows = {role: read_window(binaries[role], path, repetitions) for role in order}
                        if len({(r["calls"], r["answer"]) for r in rows.values()}) != 1:
                            raise ValueError(f"CID result or denominator changed for {group}/{name}")
                        eligible = all(r["cpu_ns"] >= .99 * r["wall_ns"] for r in rows.values())
                        attempts.append({"block": block, "order": order, "arms": rows, "eligible": eligible})
                        if eligible:
                            accepted.append(rows)
                            break
                comparisons = {}
                for a, b in itertools.permutations(arms, 2):
                    ratios = [r[a]["wall_ns"] / r[b]["wall_ns"] for r in accepted]
                    if ratios:
                        comparisons[a + "/" + b] = {"median": statistics.median(ratios), "interval95": median_interval(ratios)}
                result["cohorts"][group][name] = {"attempts": attempts, "accepted": len(accepted), "paired": comparisons}
    (work / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(work / "result.json")


if __name__ == "__main__":
    main()
