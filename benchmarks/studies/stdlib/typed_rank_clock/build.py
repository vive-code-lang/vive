"""Build the three original rank subjects in both recorded link orders."""
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess

from prepare import SOURCE, stage


def metadata():
    return json.loads(gzip.decompress((SOURCE / "history.json.gz").read_bytes()))["protocol"]


def prepare_frames(folder, inputs):
    frames = json.loads(gzip.decompress((SOURCE / "frames.json.gz").read_bytes()))
    for name, index in frames["names"].items():
        (folder / name).write_text(frames["frames"][index])
    for label, values in inputs.items():
        (folder / (label + ".input")).write_text(" ".join(map(str, values)) + "\n")


def marked_client(owners):
    # The two insertions are from profile_natural.py::build at 8b00df7c.
    body = owners.read_text().replace("private record ResidentOrder",
        "private foreign trusted nounwind proc seen_id c natural_read_id in id:word ok = err =\n"
        "private record ResidentOrder")
    readback = body.index("  drop payload", body.index("private proc drain_residents"))
    return body[:readback] + "  call seen_id id -> recorded recorded\nrecorded:\n" + body[readback:]


def compile_products(args):
    source = stage(args.repo, args.cache)
    normal_core = source / "normal/core"
    issuer = normal_core / ".lake/build/bin/nativeC"
    products = args.cache / "typed-rank-clock-products"
    products.mkdir(parents=True, exist_ok=True)
    marker = products / "build.json"
    if marker.is_file():
        return products
    if not issuer.is_file():
        lake = shutil.which(args.lake) or args.lake
        environment = {**os.environ, "PATH": str(Path(lake).resolve().parent) + os.pathsep + os.environ["PATH"]}
        with (args.cache / "lake.log").open("w") as log:
            subprocess.run([lake, "build", "nativeC"], cwd=normal_core, env=environment,
                           stdout=log, stderr=subprocess.STDOUT, check=True)
    rustc = args.rustc or subprocess.check_output(
        ["rustup", "which", "--toolchain", "1.88.0", "rustc"], text=True).strip()
    rust_version = subprocess.check_output([rustc, "--version"], text=True).strip()
    if not rust_version.startswith("rustc 1.88.0 "):
        raise ValueError("The original Rust identity frames use rustc 1.88.0.")
    commands = []

    def execute(argv, **options):
        argv = list(map(str, argv))
        commands.append(argv)
        subprocess.run(argv, check=True, **options)

    bench = Path("core/bench/slice-bound-sort")
    body = marked_client(source / "normal" / bench / "owners.vive")
    objects = {}
    for role in ("normal", "selected"):
        probe = source / role / bench / "measured.vive"
        probe.parent.mkdir(parents=True, exist_ok=True)
        probe.write_text(body)
        unit = products / role / "unit.c"
        unit.parent.mkdir(exist_ok=True)
        with unit.open("w") as output:
            execute([issuer, "export", probe, "natural_residents", "vive_natural",
                     "--trust-foreign-module", probe], stdout=output)
        objects[role] = products / (role + ".o")
        execute([args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-I", normal_core / "runtime",
                 "-c", unit, "-o", objects[role]])
    objects["rust"] = products / "stock.a"
    execute([rustc, "--edition=2021", "-O", "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort",
             "--crate-type=staticlib", "--remap-path-prefix",
             f"{SOURCE}=/tmp/xatu-stdlib-20261030/host-restart-1817",
             SOURCE / "clock-typed-rank.rs", "-o", objects["rust"]])
    for role, adapter in objects.items():
        driver = products / (role + "-driver.o")
        subject = "rust_natural" if role == "rust" else "vive_natural"
        execute([args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-DSUBJECT=" + subject,
                 "-c", SOURCE / "clock-typed-rank.c", "-o", driver])
        for layout, ordered in (("driver-first", (driver, adapter)), ("adapter-first", (adapter, driver))):
            execute([args.cc, "-Wl,--start-group", *ordered, "-Wl,--end-group", "-lpthread", "-lm",
                     "-ldl", "-o", products / (role + "-" + layout)])
    marker.write_text(json.dumps({"commands": commands, "rust": rust_version,
                      "cc": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0]},
                      indent=2) + "\n")
    return products


def bindings(products, folder, protocol):
    executables = {f"select/{role}/{layout}": str(products / f"{role}-{layout}")
                   for role in ("normal", "selected", "rust") for layout in ("driver-first", "adapter-first")}
    prepare_frames(folder, protocol["inputs"])
    return {"operation": protocol["operation"], "original": protocol["source_original"],
            "selected": protocol["source_selected"], "issuer": protocol["issuer"], "rust": protocol["rust"],
            "inputs": protocol["inputs"], "cases": protocol["cases"], "executables": executables,
            "bytes": {"select/" + label: 8 * values[0] for label, values in protocol["inputs"].items()}}


def qualify(binding, folder):
    rows = []
    for label, values in binding["inputs"].items():
        for role in ("normal", "selected", "rust"):
            for layout in ("driver-first", "adapter-first"):
                exe = binding["executables"][f"select/{role}/{layout}"]
                for reps in (1, 3):
                    output = subprocess.check_output([exe, folder / (label + ".input"),
                         folder / f"select-{label}-{role}.expected", str(reps)], text=True)
                    count, size, wall, thread = map(int, output.split())
                    if (count, size) != (reps, 8 * values[0]) or min(wall, thread) <= 0:
                        raise ValueError((label, role, layout, reps, output))
                    rows.append([label, role, layout, reps, wall, thread])
    return rows
