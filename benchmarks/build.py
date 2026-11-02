"""Prepare portable generated C, then compile all arms with the target's native tools."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import subprocess
import tempfile

from .catalog import MODULE, ROOT, case_rows


def command(args, *, cwd=None, env=None, log=None):
    args = [str(a) for a in args]
    if log is not None:
        log.append(args)
    p = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError(f"{shlex.join(args)}\n{p.stderr or p.stdout}")
    return p.stdout


def revision(root):
    return command(["git", "-C", root, "rev-parse", "HEAD"]).strip()


def lake_for(core, requested):
    requested = requested or shutil.which("lake")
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


def prepare(out, kernels, cases, after, before, lake):
    out.mkdir(parents=True, exist_ok=True)
    keys = list(dict.fromkeys(c.kernel for c in cases))
    meta = {"suite_revision": revision(ROOT), "cases": case_rows(cases), "kernels": {}, "compilers": {}}
    # Controls and transitive Core imports may live outside the case directory.
    meta["workload_dirty"] = bool(command(["git", "-C", ROOT, "status", "--porcelain"]))
    shutil.copytree(MODULE / "native", out / "driver", dirs_exist_ok=True)
    for key in keys:
        k = kernels[key]
        dst = out / "kernels" / key
        dst.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(k.cpp, dst / "baseline.cpp")
        shutil.copyfile(k.rust, dst / "baseline.rs")
        shutil.copyfile(k.directory / "workload.cpp", dst / "workload.cpp")
        shutil.copyfile(ROOT / k.source, dst / "program.vive")
        for source in k.support:
            shutil.copyfile(source, dst / source.name)
        meta["kernels"][key] = {"source": k.source, "procedure": k.procedure, "description": k.description,
                                "evidence": k.evidence, "support": [p.name for p in k.support]}
    checkouts = {"before": before, "after": after} if before else {"after": after}
    for arm, checkout in checkouts.items():
        core = checkout.resolve() / "core"
        executable = lake_for(core, lake)
        env = os.environ.copy()
        if os.path.dirname(executable):
            env["PATH"] = str(Path(executable).resolve().parent) + os.pathsep + env["PATH"]
        command([executable, "build", "nativeC"], cwd=core, env=env)
        compiler = core / ".lake/build/bin/nativeC"
        # The released standard library records which source spelling this compiler accepts.
        directive = "import storage" in (core / "std/bit_reader_le.vive").read_text().splitlines()
        meta["compilers"][arm] = {"revision": revision(checkout), "storage_directive": directive,
                                  "core_dirty": bool(command(["git", "-C", checkout, "status", "--porcelain", "--", "core"]))}
        runtime = out / "runtime" / arm
        runtime.mkdir(parents=True, exist_ok=True)
        for source in (core / "runtime").iterdir():
            if source.suffix in {".h", ".c"}:
                shutil.copyfile(source, runtime / source.name)
        with tempfile.TemporaryDirectory(prefix="vive-bench-source-") as temp:
            directory = Path(temp)
            (directory / "repo").symlink_to(ROOT, target_is_directory=True)
            for key in keys:
                k = kernels[key]
                entry = ROOT / k.source
                if directive and k.legacy_storage:
                    entry = directory / "entry.vive"
                    entry.write_text(f"import storage\nimport repo/{k.source}\n")
                code = command([compiler, "export", entry, k.procedure, "vive_bench_" + key])
                (out / "kernels" / key / (arm + ".c")).write_text(code)
    (out / "manifest.json").write_text(json.dumps(meta, indent=2) + "\n")
    return meta


def compile_native(prepared, out, meta, cases, cc, cxx, rustc, jobs):
    out.mkdir(parents=True, exist_ok=True)
    darwin = platform.system() == "Darwin"
    libflag, suffix = ("-dynamiclib", ".dylib") if darwin else ("-shared", ".so")
    arch = "-mcpu=native" if platform.machine().lower() in {"arm64", "aarch64"} else "-march=native"
    flags = ["-O3", arch, "-fPIC", "-pthread"]
    rust_flags = ["--edition=2021", "--crate-type=cdylib", "-Copt-level=3", "-Ctarget-cpu=native", "-Cpanic=abort"]
    versions = {tool: command([exe, "--version"]).splitlines()[0] for tool, exe in
                [("clang", cc), ("clang++", cxx), ("rustc", rustc)]}
    if any("clang" not in versions[k].lower() for k in ("clang", "clang++")):
        raise ValueError("the Vive C and C++ controls require Clang")
    runtime_objects = {}
    setup_commands = []
    for arm in meta["compilers"]:
        runtime = prepared / "runtime" / arm
        obj = out / f"runtime-{arm}.o"
        command([cc, *flags, "-std=c11", "-I", runtime, "-c", runtime / "runtime.c", "-o", obj], log=setup_commands)
        runtime_objects[arm] = obj
    keys = list(dict.fromkeys(c.kernel for c in cases))
    arms = [*meta["compilers"], "cpp", "rust"]
    def build_kernel(key):
        inputs, folder = prepared / "kernels" / key, out / key
        folder.mkdir(parents=True, exist_ok=True)
        log = []
        driver = folder / "driver"
        command([cxx, "-std=c++17", "-O3", arch, "-I", prepared / "driver", prepared / "driver/driver.cpp",
                 inputs / "workload.cpp", *([] if darwin else ["-ldl"]), "-o", driver], log=log)
        support = []
        for filename in meta["kernels"][key]["support"]:
            if Path(filename).suffix != ".c":
                continue
            obj = folder / (Path(filename).stem + ".o")
            command([cc, *flags, "-std=c11", "-I", prepared / "runtime/after", "-c", inputs / filename, "-o", obj], log=log)
            support.append(obj)
        if support:
            support.append(runtime_objects["after"])
        outputs = {}
        for arm in arms:
            obj, lib = folder / (arm + ".o"), folder / (arm + suffix)
            if arm == "rust":
                command([rustc, *rust_flags, "--crate-name", "bench_" + key, inputs / "baseline.rs",
                         "--emit", f"obj={obj},link={lib}", *(f"-Clink-arg={o}" for o in support),
                         "-Clink-arg=-pthread"], log=log)
            elif arm == "cpp":
                command([cxx, *flags, "-std=c++17", "-c", inputs / "baseline.cpp", "-o", obj], log=log)
                command([cxx, libflag, "-pthread", obj, *support, "-o", lib], log=log)
            else:
                command([cc, *flags, "-std=c11", "-I", prepared / "runtime" / arm,
                         "-c", inputs / (arm + ".c"), "-o", obj], log=log)
                command([cc, libflag, "-pthread", obj, runtime_objects[arm], "-o", lib], log=log)
            symbol = (arm + "_" + key) if arm in ("cpp", "rust") else ("vive_bench_" + key)
            outputs[arm] = {"library": str(lib), "object": str(obj), "symbol": symbol}
        (folder / "commands.json").write_text(json.dumps(log, indent=2) + "\n")
        return key, {"driver": str(driver), "arms": outputs}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        products = dict(pool.map(build_kernel, keys))
    (out / "runtime-commands.json").write_text(json.dumps(setup_commands, indent=2) + "\n")
    return products, {"versions": versions, "c_flags": flags, "rust_flags": rust_flags}
