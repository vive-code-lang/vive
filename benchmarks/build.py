"""Prepare portable generated C, then compile all arms with the target's native tools."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import nullcontext
from dataclasses import dataclass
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

from .catalog import MODULE, ROOT, case_rows
from .inputs import provenance
from .toolchain_sources import issuer_lock


def command(args, *, cwd=None, env=None, log=None):
    args = [str(a) for a in args]
    if log is not None:
        log.append(args)
    p = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True)
    if p.returncode:
        output = "\n".join(stream for stream in (p.stdout, p.stderr) if stream)
        raise RuntimeError(f"{shlex.join(args)}\n{output}")
    return p.stdout


def revision(root):
    return command(["git", "-C", root, "rev-parse", "HEAD"]).strip()


def lake_for(core, requested):
    requested = requested or os.environ.get("VIVE_BENCH_LAKE") or shutil.which("lake")
    if requested:
        return requested
    version = (core / "lean-toolchain").read_text().strip().split(":v")[-1]
    common = Path(command(["git", "-C", core, "rev-parse", "--path-format=absolute", "--git-common-dir"]).strip())
    target = platform.system().lower()
    if platform.machine().lower() in {"aarch64", "arm64"}:
        target += "_aarch64"
    cached = common.parent / ".research-cache/toolchains" / f"lean-{version}-{target}/bin/lake"
    if cached.is_file():
        return str(cached)
    raise ValueError(f"Install Lean {version} with elan or pass --lake /path/to/lake")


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
        # Resolving the python symlink would lose the selected virtual environment.
        compiler, runtime, stdlib, version = json.loads(command([
            source.absolute(), "-I", "-c",
            "import json, vive; from importlib.metadata import version; "
            "print(json.dumps([str(vive.compiler), str(vive.runtime), str(vive.stdlib), version('vive-compiler')]))",
        ]))
        return Toolchain(Path(compiler), Path(runtime), Path(stdlib), lake, {
            "revision": version.partition("+g")[2].split(".")[0] or None,
            "wheel_version": version,
        })

    core = source.resolve() / "core"
    lake = lake_for(core, lake)
    return Toolchain(build_compiler(core, lake), core / "runtime", core / "std", lake, {
        "revision": revision(source),
        "core_tree": command(["git", "-C", source, "rev-parse", "HEAD:core"]).strip(),
        "core_dirty": bool(command(["git", "-C", source, "status", "--porcelain", "--", "core"])),
    })


def freeze_kernel(kernel, dest, source_dir, *, lake=None):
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


def export_flags(kernel, modules):
    def selected(path):
        return modules.get(ROOT / path, ROOT / path)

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
    sources = {"before": before, "after": after} if before else {"after": after}
    builds = {source: toolchain(source, lake) for source in dict.fromkeys(sources.values())}
    compilers = {}
    for arm, source in sources.items():
        build = builds[source]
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
    with tempfile.TemporaryDirectory(prefix="vive-bench-source-") as temp:
        modules = {arm: library_modules(builds[source].stdlib, Path(temp) / "stdlib" / arm)
                   for arm, source in sources.items()} if compiler_stdlib else {}
        def emit(key):
            k = kernels[key]
            directory, dest = Path(temp).resolve() / key, out / "kernels" / key
            entry = freeze_kernel(k, dest, directory, lake=builds[after].lake)
            for arm, (compiler, directive, options) in compilers.items():
                unit = entry
                if directive and k.legacy_storage:
                    unit = directory / (arm + "-entry.vive")
                    unit.write_text(f"import storage\nimport {os.path.relpath(entry, directory)}\n")
                flags = export_flags(k, modules.get(arm, {}))
                code = command([compiler, "export", unit, k.procedure, "vive_bench_" + key, *flags, *options])
                (dest / (arm + ".c")).write_text(code)
            return key, {"source": k.source, "module_choices": dict(k.module_choices), "procedure": k.procedure, "description": k.description,
                         "evidence": k.evidence, "support": [p.name for p in k.support],
                         "providers": [p.name for p in k.providers], "runtime_sources": list(k.runtime_sources),
                         "symbols": k.symbols, "cpp_standard": k.cpp_standard, "rust_cfg": list(k.rust_cfg),
                         "rust_static_host": k.rust_static_host}
        meta["kernels"] = parallel_kernels(emit, keys, jobs, out)
    (out / "manifest.json").write_text(json.dumps(meta, indent=2) + "\n")
    return meta


def parallel_kernels(operation, keys, jobs, out):
    products, failures = {}, {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = {pool.submit(operation, key): key for key in keys}
        for future in as_completed(futures):
            key = futures[future]
            try:
                _, products[key] = future.result()
            except (OSError, RuntimeError, ValueError) as error:
                failures[key] = str(error)
    if failures:
        path = out / "failures.json"
        path.write_text(json.dumps(failures, indent=2) + "\n")
        first = next(iter(failures.values()))
        raise RuntimeError(f"{len(failures)} kernels failed. All errors: {path}\n{first}")
    return {key: products[key] for key in keys}


def compile_native(prepared, out, meta, cases, cc, cxx, rustc, jobs):
    out.mkdir(parents=True, exist_ok=True)
    darwin = platform.system() == "Darwin"
    libflag, suffix = ("-dynamiclib", ".dylib") if darwin else ("-shared", ".so")
    arch = "-mcpu=native" if platform.machine().lower() in {"arm64", "aarch64"} else "-march=native"
    flags = ["-O3", arch, "-fPIC", "-pthread"]
    provider_flags = [*flags, "-std=c11", "-I", prepared / "driver"]
    rust_flags = ["--edition=2021", "--crate-type=cdylib", "-Copt-level=3", "-Ctarget-cpu=native", "-Cpanic=abort"]
    versions = {tool: command([exe, "--version"]).splitlines()[0] for tool, exe in
                [("clang", cc), ("clang++", cxx), ("rustc", rustc)]}
    rust_details = command([rustc, "-vV"]).splitlines()
    versions["rust_llvm"] = next(line.split(": ", 1)[1] for line in rust_details if line.startswith("LLVM version: "))
    if any("clang" not in versions[k].lower() for k in ("clang", "clang++")):
        raise ValueError("the Vive C and C++ controls require Clang")
    # rustc links with -nodefaultlibs. Linked Clang providers can depend on
    # compiler builtins, including the ELF CPU-feature initialization object.
    provider_runtime = []
    if not darwin and any(meta["kernels"][case.kernel]["support"] for case in cases):
        builtins = command([cc, "-print-libgcc-file-name"]).strip()
        provider_runtime = [f"-Clink-arg={builtins}"]
    runtime_objects = {}
    setup_commands = []
    for arm in meta["compilers"]:
        runtime = prepared / "runtime" / arm
        obj = out / f"runtime-{arm}.o"
        command([cc, *flags, "-std=c11", "-I", runtime, "-c", runtime / "runtime.c", "-o", obj], log=setup_commands)
        runtime_objects[arm] = obj
    keys = list(dict.fromkeys(c.kernel for c in cases))
    standards = {key: meta["kernels"][key].get("cpp_standard", "c++17") for key in keys}
    driver_flags = ["-O3", arch, "-I", prepared / "driver"]
    drivers = {}
    for standard in dict.fromkeys(standards.values()):
        option = "-std=" + standard
        obj = out / f"driver-{standard}.o"
        command([cxx, option, *driver_flags, "-c", prepared / "driver/driver.cpp",
                 "-o", obj], log=setup_commands)
        drivers[standard] = option, obj
    arms = [*meta["compilers"], "cpp", "rust"]
    def build_kernel(key):
        inputs, folder = prepared / "kernels" / key, out / key
        spec = meta["kernels"][key]
        folder.mkdir(parents=True, exist_ok=True)
        log = []
        driver = folder / "driver"
        standard, main = drivers[standards[key]]
        command([cxx, standard, *driver_flags, main,
                 inputs / "workload.cpp", *([] if darwin else ["-ldl"]), "-o", driver], log=log)
        support = []
        for filename in spec["support"]:
            if Path(filename).suffix != ".c":
                continue
            obj = folder / (Path(filename).stem + ".o")
            command([cc, *provider_flags, "-I", prepared / "runtime/after", "-c", inputs / filename, "-o", obj], log=log)
            support.append(obj)
        if support:
            support.append(runtime_objects["after"])
        outputs = {}
        for arm in arms:
            obj, lib = folder / (arm + ".o"), folder / (arm + suffix)
            if arm == "rust":
                cfg = [arg for feature in spec.get("rust_cfg", []) for arg in ("--cfg", feature)]
                if spec.get("rust_static_host"):
                    # A C host can supply the measured entry point for a Rust worker.
                    archive = folder / "rust-worker.a"
                    static_flags = ["--crate-type=staticlib" if f == "--crate-type=cdylib" else f for f in rust_flags]
                    command([rustc, *static_flags, *cfg, "--crate-name", "bench_" + key, inputs / "baseline.rs",
                             "--emit", f"obj={obj},link={archive}"], log=log)
                    command([cc, libflag, *support, archive, "-pthread", "-lm", *([] if darwin else ["-ldl"]),
                             "-o", lib], log=log)
                else:
                    command([rustc, *rust_flags, *cfg, "--crate-name", "bench_" + key, inputs / "baseline.rs",
                             "--emit", f"obj={obj},link={lib}", *(f"-Clink-arg={o}" for o in support),
                             *(provider_runtime if support else []),
                             "-Clink-arg=-pthread"], log=log)
            elif arm == "cpp":
                defines = ["-DVIVE_NATIVE_PROVIDERS"] if spec.get("module_choices") else []
                command([cxx, *flags, standard, *defines, "-c", inputs / "baseline.cpp", "-o", obj], log=log)
                command([cxx, libflag, "-pthread", obj, *support, "-o", lib], log=log)
            else:
                runtime = prepared / "runtime" / arm
                sources = [*(runtime / p for p in spec.get("runtime_sources", [])),
                           *(inputs / p for p in spec.get("providers", []))]
                providers = []
                for source in sources:
                    provider = folder / (arm + "-" + source.stem + ".o")
                    command([cc, *provider_flags, "-I", runtime, "-I", inputs, "-c", source, "-o", provider], log=log)
                    providers.append(provider)
                command([cc, *flags, "-std=c11", "-I", runtime,
                         "-c", inputs / (arm + ".c"), "-o", obj], log=log)
                command([cc, libflag, "-pthread", obj, *providers, runtime_objects[arm], "-o", lib], log=log)
            symbol = spec.get("symbols", {}).get(arm, arm + "_" + key) if arm in ("cpp", "rust") else "vive_bench_" + key
            outputs[arm] = {"library": str(lib), "object": str(obj), "symbol": symbol}
        (folder / "commands.json").write_text(json.dumps(log, indent=2) + "\n")
        return key, {"driver": str(driver), "inputs": str(inputs), "arms": outputs,
                     "stream_samples": meta.get("stream_samples", False),
                     "batch_checks": meta.get("batch_checks", False)}
    products = parallel_kernels(build_kernel, keys, jobs, out)
    (out / "runtime-commands.json").write_text(json.dumps(setup_commands, indent=2) + "\n")
    return products, {"versions": versions, "c_flags": flags, "rust_flags": rust_flags}
