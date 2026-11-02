"""Issue the original search and remove only the selected generated-C guard."""
from dataclasses import dataclass
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core


@dataclass(frozen=True)
class Worker:
    issuer: str
    guards: tuple[str, ...] = ()


@dataclass(frozen=True)
class Edition:
    name: str
    revision: str
    journal: str
    workers: dict[str, Worker]

    @property
    def methods(self):
        return (*self.workers, "rust", "cpp")

    @property
    def issuers(self):
        return tuple(dict.fromkeys(worker.issuer for worker in self.workers.values()))


ISSUERS = {
    "midpoint": "4060a812de496b03c59e714f0ad121afaf1b3883",
    "window": "28faa9d0a16774e2270b71827adf138608d650ec",
    "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
    "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd",
}
MID = "if (!(s6 < (*a0).len)) goto L16; "
LAST = "if (!((*a3) < (*a0).len)) goto L16; "
EDITIONS = {
    "midpoint": Edition("midpoint", ISSUERS["midpoint"], "midpoint", {
        "base": Worker("midpoint"), "omit": Worker("midpoint", ("if (!(s5 < (*a0).len)) goto L15; ",))}),
    "window": Edition("window", ISSUERS["window"], "window", {
        "base": Worker("window"), "mid": Worker("window", (MID,)),
        "last": Worker("window", (LAST,)), "both": Worker("window", (MID, LAST))}),
    "frozen": Edition("frozen", ISSUERS["window"], "midpoint", {
        "before": Worker("before"), "after": Worker("after")}),
}
ALGORITHMS = Path("core/bench/algorithms")
DRIVER = Path("core/bench/owned-vector/driver.c")
SOURCE = ALGORITHMS / "search.vive"
CFLAGS = ("-O3", "-march=x86-64-v3", "-std=c11")
RUSTFLAGS = ("--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
             "-Cpanic=abort", "-Ctarget-cpu=x86-64-v3")


def inputs(repo, cache, edition):
    target = cache / "inputs" / edition.revision
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
                source = Path(tmp) / "source"
                source.mkdir()
                paths = [str(SOURCE), "core/std/search.vive", str(DRIVER), *(str(ALGORITHMS / name)
                                        for name in ("controls.cpp", "controls.rs", "measure.py"))]
                archive(repo, edition.revision, paths, source)
                source.rename(target)
    return target


def compiler(repo, cache, name, override, lake):
    core = override or prepare_core(repo, cache, ISSUERS[name])
    binary = core / ".lake/build/bin/nativeC"
    with issuer_lock(cache / "nativeC" / ISSUERS[name]):
        if not binary.is_file():
            subprocess.run([lake, "build", "nativeC"], cwd=core, check=True)
    return core


def changed_unit(original, guards):
    source = original
    for guard in guards:
        if source.count(guard) != 1:
            raise ValueError(f"expected one generated guard {guard!r}")
        source = source.replace(guard, "")
    return source


def export(source, core, issuer, temporary):
    entry = source / SOURCE
    if issuer == "after":
        # The unified frontend imports storage through its prelude.
        for relative in (SOURCE, Path("core/std/search.vive")):
            output = temporary / relative
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_text((source / relative).read_text().replace("import storage\n", ""))
        entry = temporary / SOURCE
    return subprocess.check_output(
        [core / ".lake/build/bin/nativeC", "export", entry, "search_run", "vive_search"], text=True)


def products(args, edition, source, cores):
    target = args.cache / "products" / edition.name
    settings = {"revision": edition.revision, "issuers": {k: str(v.resolve()) for k, v in cores.items()},
                "tools": {key: shutil.which(getattr(args, key)) for key in ("cc", "cxx", "rustc")}}
    with issuer_lock(target):
        candidates = [target, *target.parent.glob(edition.name+"-toolchain-*")]
        for candidate in candidates:
            marker = candidate / "build.json"
            if marker.is_file() and json.loads(marker.read_text())["settings"] == settings:
                return candidate
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            scratch = Path(temporary)
            out = scratch / "product"
            out.mkdir()
            originals = {name: export(source, core, name, out) for name, core in cores.items()}
            for name, symbol in (("vive-clock", "vive_search"), ("control-clock", "run_search")):
                subprocess.run([args.cc, *CFLAGS, "-DKERNEL="+symbol, "-c", source / DRIVER,
                                "-o", out / (name+".o")], check=True)
            for name, worker in edition.workers.items():
                unit = out / (name+".c")
                unit.write_text(changed_unit(originals[worker.issuer], worker.guards))
                obj = out / (name+".o")
                subprocess.run([args.cc, *CFLAGS, "-DVIVE_OBSERVE=0", "-I", cores[worker.issuer] / "runtime",
                                "-c", unit, "-o", obj], check=True)
                subprocess.run([args.cc, out / "vive-clock.o", obj, "-pthread", "-lm", "-ldl",
                                "-o", out / name], check=True)
            bench = source / ALGORITHMS
            subprocess.run([args.cxx, "-O3", "-march=x86-64-v3", "-std=c++20", "-c",
                            bench / "controls.cpp", "-o", out / "cpp.o"], check=True)
            subprocess.run([args.rustc, *RUSTFLAGS, bench / "controls.rs", "-o", out / "rust.a"], check=True)
            for name, linker, obj in (("cpp", args.cxx, "cpp.o"), ("rust", args.cc, "rust.a")):
                subprocess.run([linker, out / "control-clock.o", out / obj, "-pthread", "-lm", "-ldl",
                                "-o", out / name], check=True)
            versions = {name: subprocess.check_output([path, "--version"], text=True).splitlines()[0]
                        for name, path in settings["tools"].items()}
            (out / "build.json").write_text(json.dumps({"settings": settings, "versions": versions,
                                                       "C_flags": CFLAGS, "Rust_flags": RUSTFLAGS}, indent=2)+"\n")
            if target.exists():
                target = target.with_name(edition.name+"-toolchain-"+scratch.name)
            out.rename(target)
    return target
