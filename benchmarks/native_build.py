"""Compile a prepared suite and link the driver and libraries on the target host."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from functools import cached_property
import json
from pathlib import Path
import platform

from .build import build_results, command


@dataclass
class Recipe:
    objects: list = field(default_factory=list)
    links: list = field(default_factory=list)

    def compile(self, compiler, source, target):
        self.objects.append([*compiler, "-c", source, "-o", target])
        return target

    def save(self, path):
        path.write_text(json.dumps(self.objects + self.links, default=str, indent=2) + "\n")


class Host:
    def __init__(self, cc, cxx, rustc):
        darwin = platform.system() == "Darwin"
        self.libflag, self.suffix = ("-dynamiclib", ".dylib") if darwin else ("-shared", ".so")
        self.dl = [] if darwin else ["-ldl"]
        arch = "-mcpu=native" if platform.machine().lower() in {"arm64", "aarch64"} else "-march=native"
        flags = ["-O3", arch, "-fPIC", "-pthread"]
        rust_flags = ["--edition=2021", "--crate-type=cdylib", "-Copt-level=3", "-Ctarget-cpu=native", "-Cpanic=abort"]
        versions = {name: command([exe, "--version"]).splitlines()[0] for name, exe in
                    [("clang", cc), ("clang++", cxx)]}
        if any("clang" not in version.lower() for version in versions.values()):
            raise ValueError("the Vive C and C++ controls require Clang")
        rust_details = command([rustc, "-vV"]).splitlines()
        versions["rustc"] = rust_details[0]
        versions["rust_llvm"] = next(line.split(": ", 1)[1] for line in rust_details if line.startswith("LLVM version: "))
        self.report = {"versions": versions, "c_flags": flags, "rust_flags": rust_flags}
        self.cc = cc
        self.c = [cc, *flags, "-std=c11"]
        self.cpp = [cxx, *flags]
        self.driver = [cxx, "-O3", arch]
        self.rust = [rustc, *rust_flags]

    @cached_property
    def builtins(self):
        # rustc links with -nodefaultlibs. Clang providers on ELF can depend on compiler builtins.
        return [] if platform.system() == "Darwin" else [command([self.cc, "-print-libgcc-file-name"]).strip()]

    def rust_control(self, recipe, spec, key, source, obj, lib, support):
        cfg = [arg for feature in spec.get("rust_cfg", []) for arg in ("--cfg", feature)]
        worker = [*cfg, "--crate-name", "bench_" + key, source, "--emit"]
        if spec.get("rust_static_host"):
            # A C host supplies the measured entry point for the Rust worker.
            archive = lib.with_name("rust-worker.a")
            static = ["--crate-type=staticlib" if f == "--crate-type=cdylib" else f for f in self.rust]
            recipe.objects.append([*static, *worker, f"obj={obj},link={archive}"])
            recipe.links.append([self.cc, self.libflag, *support, archive, "-pthread", "-lm", *self.dl, "-o", lib])
        else:
            extra = [*support, *self.builtins] if support else []
            stage = recipe.links if support else recipe.objects
            stage.append([*self.rust, *worker, f"obj={obj},link={lib}",
                          *(f"-Clink-arg={o}" for o in extra), "-Clink-arg=-pthread"])


def compile_native(prepared, out, meta, cases, cc, cxx, rustc, jobs):
    out.mkdir(parents=True, exist_ok=True)
    host = Host(cc, cxx, rustc)
    setup = Recipe()
    runtimes = {}
    for arm in meta["compilers"]:
        path = prepared / "runtime" / arm
        runtimes[arm] = setup.compile([*host.c, "-I", path], path / "runtime.c", out / f"runtime-{arm}.o")
    driver_flags = [*host.driver, "-I", prepared / "driver"]
    provider_flags = [*host.c, "-I", prepared / "driver"]
    drivers, recipes, products = {}, {}, {}
    for key in dict.fromkeys(c.kernel for c in cases):
        inputs, folder = prepared / "kernels" / key, out / key
        folder.mkdir(parents=True, exist_ok=True)
        recipe = recipes[key] = Recipe()
        spec = meta["kernels"][key]
        standard = spec.get("cpp_standard", "c++17")
        driver_args = [*driver_flags, "-std=" + standard]
        if standard not in drivers:
            drivers[standard] = setup.compile(driver_args, prepared / "driver/driver.cpp", out / f"driver-{standard}.o")
        workload = recipe.compile(driver_args, inputs / "workload.cpp", folder / "workload.o")
        driver = folder / "driver"
        recipe.links.append([cxx, drivers[standard], workload, *host.dl, "-o", driver])

        support = [recipe.compile([*provider_flags, "-I", prepared / "runtime/after"],
                                  inputs / name, folder / (Path(name).stem + ".o"))
                   for name in spec["support"] if Path(name).suffix == ".c"]
        if support:
            support.append(runtimes["after"])
        outputs = {}

        def output(arm, symbol):
            obj, lib = folder / (arm + ".o"), folder / (arm + host.suffix)
            outputs[arm] = {"library": str(lib), "object": str(obj), "symbol": symbol}
            return obj, lib

        for arm, runtime_obj in runtimes.items():
            obj, lib = output(arm, "vive_bench_" + key)
            runtime = prepared / "runtime" / arm
            sources = [*(runtime / p for p in spec.get("runtime_sources", [])),
                       *(inputs / p for p in spec.get("providers", []))]
            providers = [recipe.compile([*provider_flags, "-I", runtime, "-I", inputs],
                                        source, folder / (arm + "-" + source.stem + ".o"))
                         for source in sources]
            recipe.compile([*host.c, "-I", runtime], inputs / (arm + ".c"), obj)
            recipe.links.append([cc, host.libflag, "-pthread", obj, *providers, runtime_obj, "-o", lib])

        symbols = spec.get("symbols", {})
        obj, lib = output("cpp", symbols.get("cpp", "cpp_" + key))
        defines = ["-DVIVE_NATIVE_PROVIDERS"] if spec.get("module_choices") else []
        recipe.compile([*host.cpp, "-std=" + standard, *defines], inputs / "baseline.cpp", obj)
        recipe.links.append([cxx, host.libflag, "-pthread", obj, *support, "-o", lib])
        obj, lib = output("rust", symbols.get("rust", "rust_" + key))
        host.rust_control(recipe, spec, key, inputs / "baseline.rs", obj, lib, support)

        products[key] = {"driver": str(driver), "inputs": str(inputs), "arms": outputs,
                         "stream_samples": meta.get("stream_samples", False),
                         "batch_checks": meta.get("batch_checks", False)}

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        objects = [("setup", pool.submit(command, args)) for args in setup.objects]
        objects.extend((key, pool.submit(command, args)) for key, r in recipes.items() for args in r.objects)
        build_results(objects, out)
        links = [(key, pool.submit(command, args)) for key, r in recipes.items() for args in r.links]
        build_results(links, out)
    setup.save(out / "runtime-commands.json")
    for key, recipe in recipes.items():
        recipe.save(out / key / "commands.json")
    return products, host.report
