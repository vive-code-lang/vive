"""Rebuild the measured flag layouts, run metadata and library controls."""
import gzip
import json
from pathlib import Path
import shutil
import subprocess

from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, build_issuer

RECORD = "46e7f1c018e7021d0f1e0019b6db8d8b330768a9"
BASE = "3006fd1eba84df232c186f08c5363c86362dc0a3"
OCC = Path("core/bench/deque-gap/occupancy")
KINDS = ("wrap_words", "wrap_owners", "iter_words", "iter_owners")
FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
FLAGS = ["-O3", "-march=x86-64-v3"]


def staging(repo, root):
    inputs = root / "inputs"
    if not (inputs / "ready").is_file():
        inputs.mkdir(parents=True, exist_ok=True)
        archive(repo, RECORD, [str(OCC)], inputs)
        archive(repo, BASE, ["core/runtime", "core/std", "core/Vive/Values/CLayout.lean",
            "core/bench/deque-gap/controls.cpp", "core/bench/deque-gap/controls.rs",
            "core/bench/deque-gap/wrap.vive", "core/bench/deque-gap/wrap_words.vive",
            "core/bench/deque-gap/wrap_owners.vive",
            "core/bench/map-iteration/controls.cpp", "core/bench/map-iteration/controls.rs",
            "core/bench/map-iteration/fold.vive", "core/bench/map-iteration/method.vive",
            "core/bench/map-iteration/workload.vive",
            "core/bench/map-iteration/iter_words.vive", "core/bench/map-iteration/iter_owners.vive",
            "core/bench/owned-collections/word_hash.h", "core/bench/owned-collections/word_hash.rs",
            "core/bench/owned-vector/driver.c"], inputs)
        candidate = root / "candidate"
        shutil.copytree(inputs / "core/runtime", candidate / "core/runtime", dirs_exist_ok=True)
        layout = Path("core/Vive/Values/CLayout.lean")
        (candidate / layout).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(inputs / layout, candidate / layout)
        apply_patch(candidate, inputs / OCC / "run-metadata/source/runtime.patch",
                    "--no-index", "--whitespace=nowarn")
        (inputs / "ready").write_text(BASE + "\n")
    return inputs


def original_units(inputs):
    log = gzip.decompress((inputs / OCC / "run-metadata/source/build.jsonl.gz").read_bytes())
    exports = {kind: [] for kind in KINDS}
    for line in log.splitlines():
        row = json.loads(line)
        if "export" in row["argv"]:
            kind = row["argv"][-1].removeprefix("vive_")
            exports[kind].append(row["stdout"].encode())
    units = {}
    for kind, variants in exports.items():
        units[kind, "checked"], units[kind, "run"] = variants[:2]
        if kind.startswith("wrap"):
            checked = variants[2]
            hole = b"vv_slots_vacant(&(*a0), s6)"
            if checked != variants[0] or checked.count(hole) != 1:
                raise RuntimeError(f"unexpected destination diagnostic in {kind}")
            units[kind, "target"] = checked.replace(hole, b"(s6 < (*a0).cap)")
    return units


def core(args, role, inputs):
    if role in args.cores:
        return args.cores[role]
    if role == "run":
        return build_issuer(args.repo, args.cache / "compilers", "deque-occupied-runs-" + BASE, args.lake,
                            base=BASE, patch=inputs / OCC / "run-metadata/source/runtime.patch")
    return build_issuer(args.repo, args.cache / "compilers", FROZEN.get(role, BASE), args.lake)


def emitted(args, inputs, root, kind, role):
    tree = inputs
    if role == "after":
        tree = root / "unified-inputs"
        if not (tree / "ready").is_file():
            shutil.copytree(inputs / "core/std", tree / "core/std", dirs_exist_ok=True)
            for group in ("deque-gap", "map-iteration"):
                folder = tree / "core/bench" / group
                folder.mkdir(parents=True, exist_ok=True)
                for path in (inputs / "core/bench" / group).glob("*.vive"):
                    shutil.copyfile(path, folder / path.name)
            for path in tree.rglob("*.vive"):
                path.write_bytes(path.read_bytes().replace(b"import storage\n", b""))
            (tree / "ready").write_text(BASE + "\n")
    group = "deque-gap" if kind.startswith("wrap") else "map-iteration"
    compiler = core(args, role, inputs)
    code = subprocess.check_output([compiler / ".lake/build/bin/nativeC", "export",
          tree / "core/bench" / group / (kind + ".vive"), kind + "_run", "vive_" + kind])
    return code, compiler / "runtime"


def product(args, family, root, inputs, units, kind, arm):
    out = root / "products" / family / kind
    out.mkdir(parents=True, exist_ok=True)
    exe = out / arm
    if exe.is_file() and args.profile != "reissue":
        return exe
    group = "deque-gap" if kind.startswith("wrap") else "map-iteration"
    driver = inputs / "core/bench/owned-vector/driver.c"
    symbol = ("run_" if arm in ("cpp", "rust") else "vive_") + kind
    obj = out / (arm + ".o")
    if arm == "rust":
        obj = root / ("rust-" + group + ".a")
        if not obj.is_file():
            subprocess.run([args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
                "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort", inputs / "core/bench" / group / "controls.rs",
                "-o", obj], check=True)
    elif arm == "cpp":
        subprocess.run([args.cxx, *FLAGS, "-std=c++20", "-c", inputs / "core/bench" / group / "controls.cpp",
                        "-o", obj], check=True)
    else:
        if arm in FROZEN:
            code, runtime = emitted(args, inputs, root, kind, arm)
        elif family == "flags":
            code = (inputs / OCC / "sources/wrap_words.c").read_bytes()
            runtime = inputs / OCC / "sources" / arm
            if args.profile == "reissue" and emitted(args, inputs, root, kind, "checked")[0] != code:
                raise RuntimeError("flag client emission changed")
        else:
            code = units[kind, arm]
            runtime = (root / "candidate" if arm == "run" else inputs) / "core/runtime"
            if args.profile == "reissue":
                original, _ = emitted(args, inputs, root, kind, "run" if arm == "run" else "checked")
                reference = units[kind, "run" if arm == "run" else "checked"]
                if original != reference:
                    raise RuntimeError(f"changed Core emission for {kind}/{arm}")
        unit = out / (arm + ".c")
        unit.write_bytes(code)
        subprocess.run([args.cc, "-std=c11", *FLAGS, "-DVIVE_OBSERVE=0", "-I", runtime,
                        "-I", inputs / OCC / "sources", "-c", unit, "-o", obj], check=True)
    clock = out / (arm + "-clock.o")
    subprocess.run([args.cc, "-std=c11", *FLAGS, "-DKERNEL=" + symbol, "-c", driver, "-o", clock], check=True)
    link = args.cxx if arm == "cpp" else args.cc
    subprocess.run([link, *FLAGS, clock, obj, "-pthread", "-lm", "-ldl", "-o", exe], check=True)
    return exe


def allocation_program(args, root, inputs, kind, program):
    """Relink the measured worker with the original glibc allocation observer."""
    audit = root / "allocation-audit.o"
    if not audit.is_file():
        source = "core/bench/owned-vector/alloc_audit.c"
        archive(args.repo, BASE, [source], inputs)
        subprocess.run([args.cc, "-std=c11", *FLAGS, "-c", inputs / source, "-o", audit], check=True)
    clock = root / (kind + "-audit-clock.o")
    if not clock.is_file():
        subprocess.run([args.cc, "-std=c11", *FLAGS, "-DOWNED_ALLOC_AUDIT=1", "-DKERNEL=vive_" + kind,
                        "-c", inputs / "core/bench/owned-vector/driver.c", "-o", clock], check=True)
    exe = program.with_name(program.name + "-audit")
    subprocess.run([args.cc, *FLAGS, clock, audit, program.with_suffix(".o"),
                    "-pthread", "-lm", "-ldl", "-o", exe], check=True)
    return exe
