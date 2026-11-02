"""Build and launch historical text clients with their independent native controls."""
from dataclasses import dataclass
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core


@dataclass(frozen=True)
class Program:
    library: str
    driver: str
    exports: tuple[tuple[str, str, str, str], ...]
    cpp: str | None = None


PROGRAMS = {
    "append": Program("append", "utf8-mutate/measure.rs",
                      (("unit", "utf8-mutate/measure.vive", "measure_mutation", "vive_mutation"),)),
    "search": Program("search", "utf8-mutate/search_regions.rs",
                      (("unit", "utf8-mutate/search_region.vive", "search_region", "vive_search"),),
                      "utf8-mutate/search_cpp.cc"),
    "whitespace": Program("ascii", "utf8-mutate/ascii_regions.rs",
                          (("unit", "utf8-mutate/ascii_region.vive", "ascii_region", "vive_ascii_region"),)),
    "edges": Program("edges", "utf8-mutate/edge_regions.rs",
                     (("unit", "utf8-mutate/edge_regions.vive", "edge_region", "vive_edges"),)),
    "edges-cpp": Program("edges", "utf8-mutate/edge_regions.rs", (), "utf8-mutate/edge_cpp.cc"),
    "owner": Program("text", "utf8-owned-bytes/measure.rs",
                     (("owned", "utf8-owned-bytes/measure.vive", "measure_text", "vive_text"),
                      ("raw", "utf8-owned-bytes/raw.vive", "measure_raw", "vive_raw_now"))),
}


def source_snapshot(repo, cache, pin, recipe, paths, resources):
    """Restore one exact text subject from its public Git inputs and retained source edits."""
    target = cache / pin
    with issuer_lock(target):
        if not target.is_dir():
            present = subprocess.check_output(["git", "-C", repo, "ls-tree", "--name-only",
                                               recipe["base"], "--", *paths], text=True).splitlines()
            with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
                tree = Path(scratch) / "source"
                tree.mkdir()
                archive(repo, recipe["base"], present, tree)
                for revision, files in recipe.get("overlays", {}).items():
                    archive(repo, revision, files, tree)
                files = {name: resources / "inputs" / retained for name, retained in recipe.get("files", {}).items()}
                project = Path(__file__).resolve().parents[3]
                files.update({name: project / fixture for name, fixture in recipe.get("fixtures", {}).items()})
                for name, retained in files.items():
                    destination = tree / name
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(retained, destination)
                for name in recipe.get("patches", []):
                    subprocess.run(["git", "apply", (resources / "sources" / name).resolve()], cwd=tree,
                                   env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tree.parent)}, check=True)
                tree.rename(target)
    return target / "core"


def build_issuer(repo, cache, pin, lake, *, base=None, patch=None):
    core = prepare_core(repo, cache, pin, base=base, patch=patch)
    with issuer_lock(core.parent):
        if (core / ".lake/build/bin/nativeC").is_file():
            return core
        for module in {source.parent.relative_to(core) for source in (core / "Vive").rglob("*.lean")}:
            (core / ".lake/build/lib/lean" / module).mkdir(parents=True, exist_ok=True)

        # A fresh parallel Lean 4.19 build can fail writing an .olean even when its directory exists.
        # Lake keeps successful modules, so a second invocation can finish the failed writers.
        command = [lake, "build", "nativeC"]
        missing_output = False
        with subprocess.Popen(command, cwd=core, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True) as build:
            for line in build.stdout:
                print(line, end="", flush=True)
                if "failed to write '" in line and ".olean': 2 No such file or directory" in line:
                    missing_output = True
            status = build.wait()
        if status and missing_output:
            print("Retrying the unfinished Lean modules after an .olean write failed.", flush=True)
            subprocess.run(command, cwd=core, check=True)
        elif status:
            raise subprocess.CalledProcessError(status, command)
    return core


def direct_programs(root, calls):
    """Launch each ELF directly with the original argv[0] allocation size."""
    names = {}
    result = {}
    for call, (program, size) in calls.items():
        physical = program.resolve(), size
        if physical not in names:
            parent = root / str(len(names))
            parent.mkdir()
            name = parent / ("v" * (size - len(str(parent).encode()) - 1))
            name.symlink_to(physical[0])
            names[physical] = name
        result[call] = names[physical]
    return result


def rust_path_flags(driver, original):
    # rustc embeds panic locations in linked data. Preserve their placement in the original executable.
    return ["--remap-path-prefix", str(driver) + "=" + original] if original else []


def compile_program(target, kind, subject, harness, core, *, cc, cxx, rustc,
                    previous_utf8=None, transform=None, owner_check=None, rust_source_path=None):
    """Build one marked driver. Subject and harness are frozen core/bench directories."""
    program = PROGRAMS[kind]
    exports = [(label, subject / name, entry, symbol) for label, name, entry, symbol in program.exports]
    if kind == "owner":
        earlier = target / "earlier.vive"
        earlier.write_text((subject / "utf8-owned-bytes/raw.vive").read_text().replace(
            "../../std/utf8.vive", os.path.relpath(previous_utf8, target)))
        exports.append(("before", earlier, "measure_raw", "vive_raw_before"))

    flags = [cc, "-O3", "-march=x86-64-v3", "-std=c11", "-c"]
    objects = []
    for label, source, entry, symbol in exports:
        unit = target / (label + ".c")
        with unit.open("w") as generated:
            subprocess.run([core / ".lake/build/bin/nativeC", "export", source, entry, symbol,
                            "--trust-foreign-module", source], stdout=generated, check=True)
        if transform:
            transform(unit)
        obj = target / (label + ".o")
        subprocess.run([*flags, "-I", core / "runtime", unit, "-o", obj], check=True)
        objects.append(obj)
    meter = target / "meter.o"
    subprocess.run([*flags, harness / "utf8-owned-bytes/meter.c", "-o", meter], check=True)
    objects.append(meter)

    linkage = ["-L", target, "-l", "static=" + program.library]
    if program.cpp:
        obj = target / "cpp.o"
        subprocess.run([cxx, "-std=c++20", "-stdlib=libstdc++", "-O3", "-march=x86-64-v3",
                        "-c", harness / program.cpp, "-o", obj], check=True)
        if kind == "edges-cpp":
            objects.insert(0, obj)
        else:
            objects.append(obj)
        linkage.extend(["-l", "stdc++"])
    subprocess.run(["ar", "rcs", target / ("lib" + program.library + ".a"), *objects], check=True)
    rust = [rustc, "--edition=2021", "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3"]
    driver = harness / program.driver
    cfg = ["--cfg", "text_cpp"] if kind == "edges-cpp" else []
    subprocess.run([*rust, *cfg, *rust_path_flags(driver, rust_source_path), driver, *linkage,
                    "-o", target / "run"], check=True)
    if owner_check:
        subprocess.run([*rust, owner_check, *linkage, "-o", target / "check_owned"],
                       env=os.environ | {"VIVE_UTF8_OWNER_DRIVER": str(driver)}, check=True)
    return target / "run"


def instruction_count(path: Path) -> int:
    fields = {}
    with path.open() as trace:
        for line in trace:
            if line.startswith(("events:", "totals:")):
                key, values = line.split(":", 1)
                fields[key] = values.split()
    count = int(fields["totals"][fields["events"].index("Ir")])
    if not 0 < count < 2**63:
        raise ValueError(f"{path} contains an invalid instruction total of {count}")
    return count
