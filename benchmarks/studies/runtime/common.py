"""Build the historical native products and retain separate process and object metrics."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import os
import platform
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
HISTORY = ROOT / "core/bench"


def history(name, file):
    spec = spec_from_file_location(name, HISTORY / file)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


host_oracle = history("host_oracle", "host_oracle.py")


class Native:
    def __init__(self, core, out, args):
        self.core, self.out, self.args = core.resolve(), out.resolve(), args
        self.bins = self.core / ".lake/build/bin"
        self.cc, self.cxx, self.rust = args.cc, args.cxx, args.rustc
        self.commands = []
        self.runtime = self.core / "runtime"
        self.storage_directive = "import storage" in (self.core / "std/bit_reader_le.vive").read_text().splitlines()
        if not (self.runtime / "vive_core.h").exists():
            # Compile the retained host controls against this issuer's actual
            # runtime. The shared public header had an earlier include name.
            headers = self.out / "runtime-include"
            headers.mkdir(exist_ok=True)
            aliases = {p.name: p for p in self.runtime.iterdir() if p.suffix in {".c", ".h"}}
            aliases["vive_core.h"] = self.runtime / "values.h"
            for name, source in aliases.items():
                dest = headers / name
                dest.unlink(missing_ok=True)
                dest.symlink_to(source)
            self.runtime = headers

    def run(self, argv, **options):
        cmd = list(map(str, argv))
        self.commands.append(cmd)
        result = subprocess.run(cmd, cwd=self.out, capture_output=True, text=True, **options)
        if result.returncode:
            raise RuntimeError(f"{' '.join(cmd)}\n{result.stderr or result.stdout}")
        return result

    def object(self, path, name, *, cpp=False, flags=()):
        obj = self.out / (name + ".o")
        self.run([self.cxx if cpp else self.cc, "-std=c++20" if cpp else "-std=c11",
                  "-O3", "-fPIC", "-pthread", "-I", self.runtime,
                  *flags, "-c", path, "-o", obj])
        return obj

    def rust_object(self, path, name):
        obj = self.out / (name + ".o")
        self.run([self.rust, "--edition=2021", "--crate-type=lib", "--emit=obj",
                  "-Copt-level=3", "-Cpanic=abort", path, "-o", obj])
        return obj

    def rust_library(self, path, name, flags=()):
        obj = self.out / ("lib" + name + ".a")
        self.run([self.rust, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
                  "-Cpanic=abort", *flags, path, "-o", obj])
        return obj

    def link(self, name, objects, *, cpp=False):
        path = self.out / name
        libs = ["-ldl", "-lm"] if sys.platform.startswith("linux") else []
        self.run([self.cxx if cpp else self.cc, "-pthread", *objects, *libs, "-o", path])
        return path

    def emit(self, name, args, *, tool="nativeC"):
        path = self.out / (name + ".c")
        path.write_text(self.run([self.bins / tool, *args]).stdout)
        return path

    def entry(self, name, source):
        if not self.storage_directive:
            return source
        entry = self.out / (name + "-entry.vive")
        entry.write_text("import storage\nimport " + os.path.relpath(source, self.out) + "\n")
        return entry

    def export(self, name, source, proc, grants=()):
        flags = [a for grant in grants for a in ("--trust-foreign-module", grant)]
        return self.emit(name, ["export", self.entry(name, source), proc, "vive_" + name, *flags])

    def workers(self, directory, name, source, proc, callees):
        return host_oracle.issue_workers(self.core, directory, self.entry(name, source), proc,
                                         "vive_" + name, callees, run=self.run)

    def sizes(self, path, symbol=None):
        data = {"file_bytes": path.stat().st_size}
        if platform.system() == "Darwin":
            # size -m reports code separately from the enclosing Mach-O segment.
            for line in self.run(["size", "-m", path]).stdout.splitlines():
                fields = line.split()
                if len(fields) >= 4 and fields[0] == "Section" and fields[-2] == "__text):":
                    data["text_bytes"] = int(fields[-1])
        else:
            data["text_bytes"] = sum(int(line.split()[1]) for line in
                                     self.run(["size", "-A", path]).stdout.splitlines()
                                     if line.split() and line.split()[0].split(".")[:2] == ["", "text"])
        if symbol and platform.system() == "Linux":
            symbols = self.run(["nm", "-S", "--defined-only", path]).stdout.splitlines()
            extent = next(row.split()[1] for row in symbols if row.split()[-1] == symbol)
            data.update(kernel_symbol=symbol, kernel_bytes=int(extent, 16))
        return data


def process_sample(exe, argv=(), env=None):
    start = time.perf_counter_ns()
    p = subprocess.run([exe, *argv], capture_output=True, text=True, env=env, check=True, timeout=30)
    return p, time.perf_counter_ns() - start
