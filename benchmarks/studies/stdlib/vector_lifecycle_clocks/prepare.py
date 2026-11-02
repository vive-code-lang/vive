"""Issue the original vector workloads and link their two real clock placements."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import gzip
import json
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import archive, issuer_lock
from benchmarks.studies.stdlib.vectors.octet_instructions.prepare import compiler, storage_input

BEFORE = "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
AFTER = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
CFLAGS = ["-O3", "-std=c11", "-march=x86-64-v3"]
RUSTFLAGS = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
             "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort"]
VECTORS = ROOT / "benchmarks/cases/stdlib/vectors/std_vector_common"
QUEUES = ROOT / "benchmarks/cases/stdlib/queues/std_queue_common"


def history():
    with gzip.open(HERE / "original.json.gz", "rt") as data:
        return json.load(data)


def command(argv, *, output=None):
    subprocess.run([str(value) for value in argv], check=True, stdout=output)


def source(repo, cache, edition):
    pin, subject = edition["public"], edition["subject"]
    dest = cache / "sources" / pin
    with issuer_lock(dest):
        if not dest.exists():
            with tempfile.TemporaryDirectory(dir=dest.parent) as temp:
                stage = Path(temp) / "source"
                stage.mkdir()
                archive(repo, pin, ["core/std", "core/runtime", "core/bench/" + subject,
                                    "core/bench/owned-vector/driver.c",
                                    "core/bench/owned-vector/alloc_audit.c"], stage)
                stage.rename(dest)
    return dest / "core"


def workload(core, subject, kind):
    directory = core / "bench" / subject
    if subject != "sequence-shrink":
        return directory / "workload.vive"
    target = directory / (kind + "-source")
    with issuer_lock(target):
        if not target.exists():
            target.mkdir()
            spec = spec_from_file_location("sequence_fixture", directory / "check.py")
            checked = module_from_spec(spec)
            spec.loader.exec_module(checked)
            _, family, payload = kind.split("_")
            checked.fixture(target, family, payload)
            text = (directory / "lifecycle.vive.in").read_text()
            (target / "workload.vive").write_text(text.replace("@FAMILY@", family).replace("@KIND@", kind))
    return target / "workload.vive"


def issuer(repo, cache, pin, supplied):
    if pin in supplied:
        return Path(supplied[pin]["core"])
    return compiler(repo, cache, pin)


def control_library(cache, core, edition, role):
    pin, subject = edition["public"], edition["subject"]
    key = pin if role == "rust" else subject
    target = cache / "controls" / role / key
    obj = target / ("rust.a" if role == "rust" else "control.o")
    with issuer_lock(target):
        if not obj.exists():
            target.mkdir(exist_ok=True)
            if role == "rust":
                rust = [os.environ["RUSTC"]] if "RUSTC" in os.environ else ["rustup", "run", "1.88.0", "rustc"]
                command([*rust, *RUSTFLAGS,
                         core / "bench" / subject / "clock.rs", "-o", obj])
            else:
                name = "shrink.cpp" if subject == "sequence-shrink" else "lifecycle_controls.cpp"
                command([os.environ.get("CXX", "clang++-18"), "-std=c++20", "-O3", "-march=x86-64-v3",
                         "-I", QUEUES, "-c", VECTORS / name, "-o", obj])
    return obj


def product(repo, cache, edition, role, kind, supplied):
    pin, subject = edition["public"], edition["subject"]
    target = cache / "products" / pin / role / kind
    with issuer_lock(target):
        if target.exists():
            return target
        core = source(repo, cache, edition)
        driver = core / "bench/owned-vector/driver.c"
        cc = os.environ.get("CC", "clang-18")
        with tempfile.TemporaryDirectory(dir=target.parent) as temp:
            out = Path(temp) / "product"
            out.mkdir()
            symbol = "run_" + kind
            linker = cc
            pin_used = None
            if role in ("rust", "clang++"):
                obj = control_library(cache, core, edition, role)
                if role == "clang++":
                    linker = os.environ.get("CXX", "clang++-18")
            else:
                pin_used = {"before": BEFORE, "after": AFTER}.get(role, edition["issuer_source"])
                sdk = issuer(repo, cache, pin_used, supplied)
                entry = workload(core, subject, kind)
                entry = storage_input(core, entry, out, role == "after")
                symbol = "vive_" + kind
                unit = out / (kind + ".c")
                with unit.open("wb") as f:
                    command([sdk / ".lake/build/bin/nativeC", "export", entry, kind, symbol], output=f)
                obj = out / (kind + ".o")
                runtime = (core if role == "historical" else sdk) / "runtime"
                command([cc, *CFLAGS, "-DVIVE_OBSERVE=0", "-I", runtime, "-c", unit, "-o", obj])
            clock = out / "clock.o"
            command([cc, *CFLAGS, "-DKERNEL=" + symbol, "-c", driver, "-o", clock])
            for layout, parts in (("clock-first", (clock, obj)), ("kernel-first", (obj, clock))):
                command([linker, "-Wl,-u," + symbol, *parts, "-pthread", "-lm", "-ldl", "-o", out / layout])
            audit = out / "alloc_audit.o"
            command([cc, *CFLAGS, "-c", driver.parent / "alloc_audit.c", "-o", audit])
            command([cc, *CFLAGS, "-DKERNEL=" + symbol, "-DOWNED_ALLOC_AUDIT=1",
                     "-c", driver, "-o", out / "audit-clock.o"])
            command([linker, out / "audit-clock.o", audit, obj, "-pthread", "-lm", "-ldl", "-o", out / "audit"])
            (out / "source.json").write_text(json.dumps({"original_subject": edition["original"],
                "canonical_subject": pin, "issuer": pin_used, "kind": kind, "role": role,
                "symbol": symbol, "checked_compiler_source": supplied.get(pin_used, {}).get("issuer_source", pin_used),
                "clock": "core/bench/owned-vector/driver.c"}, indent=2) + "\n")
            out.rename(target)
    return target
