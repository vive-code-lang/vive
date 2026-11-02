"""Replay the original marked method procedures, whole nominal exports and compiler ELF measurements."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "footprints"))
from objects import ROOT, issuer_source
from phase import count, prepared
from exports import environment, measure, validate

REVISIONS = json.loads((HERE / "issuers.json").read_text())
FAST = {"names": {("repeated", 64)}, "traversal": {("fan", 16)}}


def sdk(role, args, toolchain):
    supplied = getattr(args, role + "_core", None)
    if supplied:
        core = supplied.resolve()
    elif args.sdk_root and role not in ("before", "after"):
        core = args.sdk_root.resolve() / role / "core"
    else:
        core = issuer_source(role, REVISIONS[role], args.cache / "issuers", args.repo)
    env = dict(os.environ, PATH=str(toolchain / "bin") + ":" + os.environ["PATH"], LEAN_SYSROOT=str(toolchain),
               LEAN_PATH=str(core / ".lake/build/lib/lean"), LIBRARY_PATH=str(toolchain / "lib"),
               VIVE_STDLIB=str(core / "std"))
    if role not in ("before", "after"):
        env["LEAN_CC"] = shutil.which("clang-18")
    native = core / ".lake/build/bin/nativeC"
    if not native.is_file():
        subprocess.run([toolchain / "bin/lake", "build", "nativeC"], cwd=core, env=env, check=True)
    return core, native, env


def compiler_size(core, native, family, unified):
    module = "Core" if unified else "Values"
    directory = core / ".lake/build/ir/Vive" / module
    result = {"nativeC": native.stat().st_size}
    if family == "traversal":
        for name in ("Instantiation.c", "Instantiation.c.o.export"):
            result[name] = (directory / name).stat().st_size
    if family == "names":
        unit = directory / "AdmissionInstances.c"
        result["generated_mentions_length"] = "longest" in unit.read_text()
        symbols = subprocess.check_output(["nm", "-S", native], text=True)
        result["length_symbols"] = [line.strip() for line in symbols.splitlines()
                                    if "AdmissionInstances" in line and "longest" in line]
    return result


def collect(args, directory):
    original = json.loads((HERE / args.family / "original.json").read_text())
    groups = list(original.items())
    if args.profile == "bounded":
        groups = groups[-1:]
    scheduled = groups if "historical" in args.cohorts else []
    reference = next(iter(original.values()))
    if "shipping" in args.cohorts:
        scheduled.append(("shipping", {slot: dict(source, role=role) for (slot, source), role in
                                       zip(reference.items(), ("before", "after"))}))
    toolchain = args.lean_sysroot or Path(subprocess.check_output(["lean", "--print-prefix"],
                                                                  cwd=args.repo / "core", text=True).strip())
    roles = {}
    rows = []
    for cohort, pair in scheduled:
        for slot, archived in pair.items():
            role = archived["role"]
            role_dir = directory / role
            role_dir.mkdir(parents=True, exist_ok=True)
            core, native, env = sdk(role, args, toolchain)
            unified = role == "after"
            native_env = environment(core)
            if role not in roles:
                roles[role] = dict(revision=REVISIONS[role], footprint=compiler_size(core, native, args.family, unified),
                                   checks=validate(core, native_env, role_dir, unified, slot))
                if args.family != "disposal":
                    executable = prepared(args.family, role, core, toolchain, env, args.cache, role_dir, unified)
                    if args.family == "traversal":
                        from traversal.grid import check_grid
                        grid = role_dir / "grid.tsv"
                        with grid.open("wb") as output:
                            subprocess.run([executable, "grid", "3"], env=env, stdout=output, check=True)
                        roles[role]["graph_grid"] = check_grid(grid)
            output = directory / cohort / slot
            output.mkdir(parents=True, exist_ok=True)
            for old in archived["marked"]:
                shape = old["mode"], old["n"]
                if args.profile == "bounded" and shape not in FAST[args.family]:
                    continue
                observed, ir = count([role_dir / "phase", shape[0], str(shape[1])],
                                     output, f"{shape[0]}-{shape[1]}", env, marked=True)
                result = observed.decode().strip()
                if result != old["result"]:
                    raise ValueError((cohort, role, shape, result, old["result"]))
                rows.append(dict(cohort=cohort, slot=slot, role=role, region="marked", mode=shape[0],
                                 size=shape[1], ir=ir, result=result,
                                 original_ir=old["ir"] if cohort != "shipping" else None))
            for old in archived["whole"]:
                size = old["records"]
                if args.profile == "bounded" and size != 16:
                    continue
                observed = measure(core, native_env, output, size, unified)
                rows.append(dict(cohort=cohort, slot=slot, role=role, region="whole", **observed,
                                 original_ir=old["ir"] if cohort != "shipping" else None))
        if cohort != "shipping":
            for size in (1, 16, 64, 128) if args.profile == "original" else (16,):
                parent = (directory / cohort / "parent" / f"scale-{size}.c").read_bytes()
                candidate = (directory / cohort / "candidate" / f"scale-{size}.c").read_bytes()
                if parent != candidate or len(candidate) != 784:
                    raise ValueError(f"{cohort} at {size}: historical 784-byte export differs")
    result = dict(study=args.family, profile=args.profile, roles=roles, observations=rows)
    if args.image_map:
        from images import compare
        result["compiler_images"] = compare({role: sdk(role, args, toolchain)[0] for role in ("before", "after")})
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("family", choices=("names", "disposal", "traversal"))
    p.add_argument("--profile", choices=("bounded", "original"), default="bounded")
    p.add_argument("--cohorts", choices=("historical", "shipping"), nargs="+", default=["historical", "shipping"])
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/core-methods")
    p.add_argument("--sdk-root", type=Path, help="historical SDKs as ROLE/core subdirectories")
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path)
    p.add_argument("--lean-sysroot", type=Path, help="matching Lean 4.19.0 toolchain")
    p.add_argument("--products", type=Path, help="retain the actual compiler outputs, linked probes and profiles")
    p.add_argument("--image-map", action="store_true", help="measure stripped shipping compilers and their linked text extents")
    p.add_argument("--out", "--output", type=Path)
    args = p.parse_args()
    start = time.monotonic()
    if args.products:
        args.products.mkdir(parents=True, exist_ok=True)
        result = collect(args, args.products.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="vive-methods-") as temporary:
            result = collect(args, Path(temporary))
    result["study_seconds"] = time.monotonic() - start
    text = json.dumps(result, separators=(",", ":")) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        print(text, end="")
