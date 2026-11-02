"""Build the real Regolith test image and the two original constituent callers."""
import json
import os
from pathlib import Path
import shutil
import subprocess

from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import issuer_lock
from benchmarks.studies.defradb.regolith_source import resolve_stock, stage_stock
from benchmarks.studies.defradb.regolith_order import borrowed_tail
from benchmarks.studies.defradb.regolith_order.issuers import FROZEN, HERE, export, source_tree
from benchmarks.studies.defradb.regolith_order.variants import external_order, fallible_loads, small_c, small_rust, timed_crate, timed_frame

SOURCE = HERE / "source"
GUARDS = ("before", "after", "fallible-chunks", "fallible-octets")
ORIGINAL = {
    "full": ("stock", "selected"),
    "borrowed": ("stock", "held", "tail", "small-word", "small-slice", "small-array", "selected"),
    "framed": ("held", "small16", "selected", "rust", "cpp"),
}
QUICK = {
    "full": ("stock", "selected"),
    "borrowed": ("stock", "tail", "selected"),
    "framed": ("held", "selected", "rust", "cpp"),
}
SHIPPING = {
    "full": ("stock", "before", "after", "cpp"),
    "borrowed": ("stock", "before", "after", "cpp"),
    "framed": ("before", "after", "rust", "cpp"),
}


def invoke(folder, tag, argv, *, cwd=None, env=None):
    command = [str(word) for word in argv]
    process = subprocess.Popen(command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    stdout, stderr = process.communicate()
    (folder / f"{tag}.stdout").write_bytes(stdout)
    (folder / f"{tag}.stderr").write_bytes(stderr)
    with (folder / "commands.jsonl").open("a") as log:
        log.write(json.dumps({"tag": tag, "argv": command, "pid": process.pid, "status": process.returncode}) + "\n")
    if process.returncode:
        raise RuntimeError(f"{tag} failed\n{stdout[-1200:].decode(errors='replace')}\n{stderr[-1500:].decode(errors='replace')}")
    return stdout


def cargo_env(args):
    env = os.environ | {"RUSTC": str(args.rustc), "PATH": str(args.rustc.parent) + os.pathsep + os.environ["PATH"]}
    if args.cargo_home:
        env["CARGO_HOME"] = str(args.cargo_home)
    if args.offline:
        env["CARGO_NET_OFFLINE"] = "true"
    return env


def crate_source(args, role, timed):
    base = stage_stock(args.regolith_repo, args.defra_repo, args.cache / "upstream")
    with issuer_lock(base / "resolved"):
        receipt = base / ".vive-production.json"
        if not receipt.exists():
            selected = resolve_stock(base, args.cargo, cargo_env(args), offline=args.offline)
            receipt.write_text(json.dumps(selected, indent=2) + "\n")

    source = args.cache / "crate" / (role + ("-clock" if timed else ""))
    with issuer_lock(source):
        complete = source / ".vive-comparator"
        if not complete.is_file():
            shutil.copytree(base, source, dirs_exist_ok=True)
            unit = source / "src/engine/internal_key.rs"
            if role != "stock":
                apply_patch(source, SOURCE / "regolith.patch", "--whitespace=nowarn")
                unit.with_name("vive_byte_order.rs").write_bytes(export(args, role, "rs"))
            with unit.open("ab") as client:
                harness = (SOURCE / "full.rs").read_bytes()
                client.write(b"\n" + (timed_crate(harness) if timed else harness))
            complete.touch()
    return source


def full_product(args, role, output, stripped, timed):
    if role == "cpp":
        flags = []
        if timed:
            invoke(output, "clock", [args.cc, "-O3", "-c", SOURCE / "clock.c", "-o", output / "clock.o"])
            flags = ["-DREGOLITH_CLOCK", output / "clock.o"]
        invoke(output, "build-cpp", [args.cxx, "-std=c++20", "-O3", SOURCE / "full.cpp", *flags, "-o", output / "subject"])
        return "measured_original_pairs"
    source = crate_source(args, role, timed)
    flavor = "stripped" if stripped else "symbols"
    target = args.cache / "targets" / (f"{role}-{flavor}" + ("-clock" if timed else ""))
    if not target.exists():
        seed = args.cargo_target_base or args.cache / "targets/stock-symbols"
        if seed.is_dir() and seed != target:
            target.parent.mkdir(parents=True, exist_ok=True)
            invoke(output, "seed-dependencies", ["cp", "-a", "--reflink=auto", seed, target])
        else:
            target.mkdir(parents=True)
    env = cargo_env(args) | {
        "CARGO_TARGET_DIR": str(target),
        "RUSTC_WRAPPER": str(SOURCE / "symbols.py"),
        "REGOLITH_KEEP_SYMBOLS": "0" if stripped else "1",
        "REGOLITH_LINK_MAP": str(output / "subject.map"),
        "REGOLITH_RUSTC_COMMAND": str(output / "rustc.json"),
    }
    # A target seeded from a sibling role can contain a completed test binary.
    # Rebuild this crate against the role's adapter while retaining its dependencies.
    invoke(output, "clean-regolith", [args.cargo, "clean", "--release", "-p", "regolith"], cwd=source, env=env)
    argv = [args.cargo, "test", "--locked", "--release", "-j", args.jobs, "-p", "regolith", "--lib",
            "--no-run", "--message-format=json"]
    if args.offline:
        argv.append("--offline")
    built = invoke(output, "build-crate", argv, cwd=source, env=env)
    messages = (json.loads(line) for line in built.splitlines())
    program, = (row["executable"] for row in messages if row.get("reason") == "compiler-artifact"
                and row["target"]["name"] == "regolith" and row["profile"]["test"] and row.get("executable"))
    exe = output / "subject"
    shutil.copy2(program, exe)
    tests = invoke(output, "internal-key-tests", [exe, "engine::internal_key::tests::", "--nocapture"], cwd=source)
    if b"12 passed; 0 failed" not in tests:
        raise ValueError("Regolith's original internal-key tests did not all pass")
    db = invoke(output, "storage-roundtrip", [exe, "tests::test_compression_lz4_roundtrip", "--exact", "--nocapture"], cwd=source)
    if b"1 passed; 0 failed" not in db:
        raise ValueError("Regolith's registered write/flush/read/reopen test failed")
    if stripped:
        return None
    names = invoke(output, "symbols", ["nm", "--defined-only", exe]).decode().splitlines()
    symbol, = (line.split()[-1] for line in names if "measured_original_pairs" in line)
    return symbol


def borrowed_product(args, role, output, timed):
    marks = output / "markers.o"
    gate = SOURCE / ("clock.c" if timed else "markers.c")
    invoke(output, "markers", [args.cc, "-O3", "-c", gate, "-o", marks])
    if role == "cpp":
        invoke(output, "build-borrowed-cpp", [args.cxx, "-std=c++20", "-O3", SOURCE / "constituent.cpp",
               marks, "-o", output / "subject"])
        return
    env = os.environ.copy()
    flags = []
    if role != "stock":
        unit = output / "byte-order.rs"
        if role in ("fallible-chunks", "fallible-octets"):
            width = 8 if role == "fallible-chunks" else 1
            unit.write_bytes(fallible_loads(export(args, "before", "rs"), export(args, "after", "rs"), width))
        elif role == "tail":
            unit.write_bytes(borrowed_tail.export(args))
        elif role.startswith("small-"):
            unit.write_text(small_rust(borrowed_tail.export(args).decode(), role.removeprefix("small-")))
        else:
            unit.write_bytes(export(args, role, "rs"))
        env["VIVE_ORDER_SOURCE"] = str(unit)
        flags = ["--cfg", "vive"]
    invoke(output, "build-borrowed", [args.rustc, "--edition=2024", "-Copt-level=3", "-Cpanic=abort",
           "-Clink-arg=" + str(marks), "-Clink-arg=-Wl,-Map," + str(output / "subject.map"),
           *flags, SOURCE / "constituent.rs", "-o", output / "subject"], env=env)


def framed_sources(args, role, output):
    stage = "held" if role in ("cpp", "rust") else "tail" if role == "small16" else role
    unit = export(args, stage, "c").decode()
    extra = []
    if role == "small16":
        unit = small_c(unit)
    if role in ("cpp", "rust"):
        unit = external_order(unit)
        extra = [output / "order.o"]
        if role == "cpp":
            invoke(output, "cpp-order", [args.cxx, "-O3", "-std=c++20", "-c", SOURCE / "control.cpp", "-o", extra[0]])
        else:
            invoke(output, "rust-order", [args.control_rustc, "--edition=2024", "--crate-type=lib", "--emit=obj",
                   "-Copt-level=3", "-Cpanic=abort", SOURCE / "control.rs", "-o", extra[0]])
    body = output / "byte-order.c"
    body.write_text(unit)
    # The original five C-frame products all linked the selected runtime header.
    runtime = source_tree(args, role if role in FROZEN else "selected") / "runtime"
    return body, runtime, extra


def framed_product(args, role, output, timed):
    body, runtime, extra = framed_sources(args, role, output)
    client = SOURCE / "constituent.c"
    if timed:
        host = output / "clock-host.c"
        host.write_text(timed_frame(client.read_text()))
        client = host
        extra.append(SOURCE / "clock.c")
    invoke(output, "build-framed", [args.cc, "-O3", "-std=c11", "-I", runtime, body,
           client, *extra, "-o", output / "subject"])


def product(args, receiver, role, *, stripped=False, timed=False):
    label = role + ("-stripped" if stripped else "") + ("-clock" if timed else "")
    output = args.cache / "products" / receiver / label
    with issuer_lock(output):
        record = output / "build.json"
        if not record.exists():
            output.mkdir(parents=True, exist_ok=True)
            symbol = None
            if receiver == "full":
                symbol = full_product(args, role, output, stripped, timed)
            elif receiver == "borrowed":
                borrowed_product(args, role, output, timed)
            else:
                framed_product(args, role, output, timed)
            record.write_text(json.dumps({"receiver": receiver, "role": role, "marker": symbol}, indent=2) + "\n")
    return output / "subject", json.loads(record.read_text())["marker"]
