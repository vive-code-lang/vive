"""Build and measure the small ELF artifacts used by the prototype studies."""

import ctypes
import gzip
import os
from pathlib import Path
import random
import resource
import signal
import statistics
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "experiments"))

from artifacts import inspect_elf
from compiler import native_link_flags


def compile_elf(out, name, source, optimization="3", *, unwind=True, tuned=True, extra=()):
    path = out / (name + ".so")
    if source.suffix == ".rs":
        command = ["rustc", "--edition=2021", "--crate-type=cdylib", "-C", "linker=clang",
                   "-C", "panic=abort", "-C", "overflow-checks=on", "-C", f"opt-level={optimization}",
                   "-C", "lto=fat", "-C", "codegen-units=1", "-C", "strip=symbols",
                   "-C", "force-unwind-tables=" + ("yes" if unwind else "no"), "-C", "link-arg=-nostdlib"]
        for flag in native_link_flags():
            command.extend(["-C", "link-arg=" + flag])
    else:
        command = (["clang++", "-std=c++17", "-fno-exceptions", "-fno-rtti"] if source.suffix == ".cpp"
                   else ["clang", "-std=gnu11"])
        command += ["-shared", "-fPIC", "-nostdlib", "-O" + optimization, "-ffunction-sections",
                    "-fdata-sections", "-Wl,--strip-all", "-fno-fast-math", "-fno-strict-aliasing"]
        command += (["-funwind-tables", "-fasynchronous-unwind-tables"] if unwind else
                    ["-fno-unwind-tables", "-fno-asynchronous-unwind-tables"])
        command += native_link_flags() if tuned else ["-Wl,--gc-sections", "-Wl,--build-id=none"]
    command += [*extra, str(source), "-o", str(path)]
    started = time.perf_counter()
    subprocess.run(command, check=True)
    row = artifact(path, time.perf_counter() - started)
    row["command"] = command
    return path, row


def artifact(path, build_seconds):
    raw = path.read_bytes()
    result = dict(file=path.name, file_bytes=len(raw),
                  gzip_bytes=len(gzip.compress(raw, mtime=0)), build_seconds=build_seconds)
    if raw.startswith(b"\x7fELF"):
        info = inspect_elf(path)
        result.update(text_bytes=info["executable_section_bytes"], padding_bytes=info["file_padding_bytes"],
                      elf_and_section_table_bytes=info["elf_and_section_table_bytes"],
                      sections=[{"name": section["name"], "bytes": section["bytes"]} for section in info["sections"]],
                      segments=info["segments"], exports=info["exports"], needed=info["needed"])
    return result


def word_function(path, name, arity=1):
    fn = getattr(ctypes.CDLL(str(path)), "bl_fn_" + name)
    fn.argtypes = [ctypes.c_int64] * arity
    fn.restype = ctypes.c_int64
    return fn


def must_trap(fn, *args):
    pid = os.fork()
    if pid == 0:
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        fn(*args)
        os._exit(0)
    _, status = os.waitpid(pid, 0)
    if not os.WIFSIGNALED(status) or os.WTERMSIG(status) not in (signal.SIGILL, signal.SIGTRAP):
        raise RuntimeError(f"{fn.__name__}{args} did not execute an overflow trap (wait status {status})")


def time_calls(calls, batch, samples):
    """Interleave equal batches and validate the last output outside the timer."""
    rows = {name: [] for name in calls}
    names = list(calls)
    rng = random.Random(437)
    for _ in range(samples):
        rng.shuffle(names)
        for name in names:
            call, expected = calls[name]
            if call() != expected:
                raise ValueError(f"incorrect result for {name}")
            start = time.perf_counter_ns()
            for _ in range(batch):
                last = call()
            elapsed = time.perf_counter_ns() - start
            if last != expected:
                raise ValueError(f"incorrect timed result for {name}")
            rows[name].append(elapsed / batch)
    return {name: dict(ns_per_call=samples, median_ns_per_call=statistics.median(samples))
            for name, samples in rows.items()}
