"""Prepare portable programs and controls for the native benchmark suite."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from dataclasses import dataclass
from functools import cache
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import subprocess
import sys
import tempfile
import tomllib

from scripts.lean_tools import lake_for
from .catalog import MODULE, ROOT, case_rows
from .inputs import migrate_sources, provenance
from .toolchain_sources import issuer_lock


def command(args, *, cwd=None, env=None):
    args = [str(a) for a in args]
    p = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True)
    if p.returncode:
        output = "\n".join(stream for stream in (p.stdout, p.stderr) if stream)
        raise RuntimeError(f"{shlex.join(args)}\n{output}")
    return p.stdout


def revision(root):
    return command(["git", "-C", root, "rev-parse", "HEAD"]).strip()


def compiler_module_prerequisites(core):
    manifest = core / "lakefile.toml"
    if not manifest.is_file():
        return []
    with manifest.open("rb") as f:
        executables = tomllib.load(f).get("lean_exe", [])
    target = next((entry for entry in executables if entry["name"] == "nativeC"), {})
    return [name for name in target.get("needs", []) if name.startswith("+") and name.endswith(":olean")]


def build_compiler(core, lake, *, immutable=False):
    compiler = core / ".lake/build/bin/nativeC"
    env = os.environ.copy()
    if os.path.dirname(lake):
        env["PATH"] = str(Path(lake).resolve().parent) + os.pathsep + env["PATH"]
    darwin = platform.system() == "Darwin"
    if darwin:
        env.setdefault("MACOSX_DEPLOYMENT_TARGET", "14.0")
    prerequisites = compiler_module_prerequisites(core)
    with issuer_lock(compiler) if darwin or prerequisites else nullcontext():
        if darwin and compiler.is_file():
            # Lake can reuse an image linked for macOS 99. Relink only the failed executable.
            cached = subprocess.run([compiler, "--help"], cwd=core, env=env,
                                    stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            if cached.returncode < 0 and b"__DATA_CONST segment missing SG_READ_ONLY flag" in cached.stderr:
                compiler.unlink()
        if immutable and compiler.is_file():
            modules = core / ".lake/build/lib/lean"
            if all((modules / (name[1:-6].replace(".", "/") + ".olean")).is_file() for name in prerequisites):
                return compiler
        if prerequisites:
            # Lake 4.19 can schedule the same module writer from the explicit facet and executable.
            command([lake, "build", *prerequisites], cwd=core, env=env)
        command([lake, "build", "nativeC"], cwd=core, env=env)
    return compiler


@dataclass(frozen=True)
class Toolchain:
    compiler: Path
    runtime: Path
    stdlib: Path
    lake: str | None
    provenance: dict


def toolchain(source, lake):
    if source.is_file():
        compiler, runtime, stdlib, version = json.loads(command([
            source, "-I", "-c",
            "import json, vive; from importlib.metadata import version; "
            "print(json.dumps([str(vive.compiler), str(vive.runtime), str(vive.stdlib), version('vive-compiler')]))",
        ]))
        return Toolchain(Path(compiler), Path(runtime), Path(stdlib), lake, {
            "revision": version.partition("+g")[2].split(".")[0] or None,
            "wheel_version": version,
        })

    core = source / "core"
    lake = lake_for(core, lake)
    return Toolchain(build_compiler(core, lake), core / "runtime", core / "std", lake, {
        "revision": revision(source),
        "core_tree": command(["git", "-C", source, "rev-parse", "HEAD:core"]).strip(),
        "core_dirty": bool(command(["git", "-C", source, "status", "--porcelain", "--", "core"])),
    })


def freeze_kernel(kernel, dest, source_dir, *, lake=None, sources=None):
    dest.mkdir(parents=True, exist_ok=True)
    source_dir.mkdir()
    (source_dir / "repo").symlink_to(ROOT, target_is_directory=True)
    files = {"baseline.cpp": kernel.cpp, "baseline.rs": kernel.rust,
             "workload.cpp": kernel.directory / "workload.cpp",
             **{p.name: p for p in kernel.support}, **{p.name: p for p in kernel.providers},
             **kernel.files}
    for name, source in files.items():
        path = dest / name
        if Path(name).is_absolute() or ".." in Path(name).parts:
            raise ValueError(f"{kernel.key}: fixture destination must stay inside its kernel: {name}")
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, path)
    entry = source_dir / "repo" / kernel.source
    if kernel.source_builder:
        # Historical generators sometimes import sibling modules with identical names.
        # Run each generator in its own interpreter, and keep its input common to all arms.
        command([sys.executable, "-I", "-S", MODULE / "source_builder.py",
                 kernel.source_builder, ROOT, source_dir, dest],
                env={**os.environ, "VIVE_BENCH_LAKE": str(lake)} if lake else None)
        entry = Path((source_dir / ".entry").read_text())
    if sources:
        entry = sources.get(entry.resolve(), entry)
    shutil.copyfile(entry, dest / "program.vive")
    return entry


def library_modules(stdlib, work):
    """Select the same two source directories distributed in a compiler wheel."""
    source = ROOT / "core/std"
    if stdlib == source:
        return {}
    work.mkdir(parents=True)
    library = work / "compiler"
    library.symlink_to(stdlib, target_is_directory=True)
    selected = {}
    for folder in (source, source / "native"):
        for path in folder.glob("*.vive"):
            relative = path.relative_to(source)
            target = library / relative
            if not target.is_file():
                # --use-module resolves both paths eagerly. An import of an
                # absent module should fail only in a workload that reaches it.
                entry = work / relative
                entry.parent.mkdir(parents=True, exist_ok=True)
                entry.write_text("import " + os.path.relpath(target, entry.parent) + "\n")
                target = entry
            selected[path] = target
    return selected


def export_flags(kernel, modules, sources=None):
    resolved = modules | (sources or {})

    def selected(path):
        return resolved.get(ROOT / path, ROOT / path)

    choices = modules.copy()
    for src, dst in kernel.module_choices:
        # Either a workload or another selected library can import src.
        choices[ROOT / src] = choices[selected(src)] = selected(dst)
    flags = [arg for src, dst in choices.items() for arg in ("--use-module", src, dst)]
    flags += [arg for p in kernel.trusted_modules for arg in ("--trust-foreign-module", selected(p))]
    flags += [arg for p in kernel.assembly for arg in ("--trust-asm-module", selected(p))]
    return flags


def prepare(out, kernels, cases, after, before, lake, jobs=4, after_without=(), compiler_stdlib=False):
    out.mkdir(parents=True, exist_ok=True)
    keys = list(dict.fromkeys(c.kernel for c in cases))
    meta = {"suite_revision": revision(ROOT), "cases": case_rows(cases), "kernels": {}, "compilers": {},
            "stream_samples": True, "batch_checks": True}
    # Controls and transitive Core imports may live outside the case directory.
    projects = {kernels[case.kernel].application for case in cases} - {None}
    meta["applications"] = provenance(projects)
    meta["workload_dirty"] = bool(command(["git", "-C", ROOT, "status", "--porcelain"])) or any(
        app["dirty"] for app in meta["applications"].values()
    )
    shutil.copytree(MODULE / "native", out / "driver", dirs_exist_ok=True)
    # Share checkout builds for this comparison. Resolving Python symlinks would
    # collapse virtual environments with different Vive versions.
    build_once = cache(toolchain)
    builds = {arm: build_once(path.absolute() if path.is_file() else path.resolve(), lake)
              for arm, path in (("before", before), ("after", after)) if path is not None}
    compilers = {}
    for arm, build in builds.items():
        # The released standard library records which source spelling this compiler accepts.
        directive = "import storage" in (build.stdlib / "bit_reader_le.vive").read_text().splitlines()
        disabled = after_without if arm == "after" else ()
        meta["compilers"][arm] = {**build.provenance, "storage_directive": directive, "disabled_passes": list(disabled)}
        if compiler_stdlib:
            meta["compilers"][arm]["stdlib_source"] = "compiler"
        compilers[arm] = (build.compiler, directive, [arg for p in disabled for arg in ("--without", p)])
        runtime = out / "runtime" / arm
        runtime.mkdir(parents=True, exist_ok=True)
        for file in build.runtime.iterdir():
            if file.suffix in {".h", ".c"}:
                shutil.copyfile(file, runtime / file.name)
    sources = migrate_sources((kernels[key] for key in keys), meta["applications"],
                              out / "sources", builds["after"].lake or "lake")
    with tempfile.TemporaryDirectory(prefix="vive-bench-source-") as temp:
        modules = {arm: library_modules(build.stdlib, Path(temp) / "stdlib" / arm)
                   for arm, build in builds.items()} if compiler_stdlib else {}
        def emit(key):
            k = kernels[key]
            directory, dest = Path(temp).resolve() / key, out / "kernels" / key
            selected = sources if k.application else {}
            entry = freeze_kernel(k, dest, directory, lake=builds["after"].lake, sources=selected)
            for arm, (compiler, directive, options) in compilers.items():
                unit = entry
                if directive and k.legacy_storage:
                    unit = directory / (arm + "-entry.vive")
                    unit.write_text(f"import storage\nimport {os.path.relpath(entry, directory)}\n")
                flags = export_flags(k, modules.get(arm, {}), selected)
                code = command([compiler, "export", unit, k.procedure, "vive_bench_" + key, *flags, *options])
                (dest / (arm + ".c")).write_text(code)
            return key, {"source": k.source, "module_choices": dict(k.module_choices), "procedure": k.procedure, "description": k.description,
                         "evidence": k.evidence, "support": [p.name for p in k.support],
                         "providers": [p.name for p in k.providers], "runtime_sources": list(k.runtime_sources),
                         "symbols": k.symbols, "cpp_standard": k.cpp_standard, "rust_cfg": list(k.rust_cfg),
                         "rust_static_host": k.rust_static_host}
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            exports = [(key, pool.submit(emit, key)) for key in keys]
            meta["kernels"] = dict(build_results(exports, out))
    (out / "manifest.json").write_text(json.dumps(meta, indent=2) + "\n")
    return meta


def build_results(pending, out):
    """Join the submitted jobs in input order and retain diagnostics by kernel."""
    results, failures = [], {}
    for key, future in pending:
        try:
            results.append(future.result())
        except (OSError, RuntimeError, ValueError) as error:
            failures.setdefault(key, []).append(str(error))
    if failures:
        path = out / "failures.json"
        errors = {key: "\n".join(messages) for key, messages in failures.items()}
        path.write_text(json.dumps(errors, indent=2) + "\n")
        first = next(iter(errors.values()))
        raise RuntimeError(f"{len(errors)} builds failed. All errors: {path}\n{first}")
    return results
