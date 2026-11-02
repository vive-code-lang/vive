"""Run the original checked resource clients and nominal module exports."""
import ctypes
import json
import os
from pathlib import Path
import subprocess
import time

from phase import count
from timings import direct

HERE = Path(__file__).resolve().parent
VALUES = (0, 1, 37, 1 << 32, (1 << 63) + 7, (1 << 64) - 1)


def input_file(name, directory, unified):
    source = (HERE / "inputs" / name).read_text()
    if unified:
        source = source.removeprefix("import storage\n")
    path = directory / name
    path.write_text(source)
    return path


def environment(core):
    env = dict(os.environ, VIVE_STDLIB=str(core / "std"))
    env.pop("LIBRARY_PATH", None)
    return env


def validate(core, env, directory, unified, slot):
    native = core / ".lake/build/bin/nativeC"
    source = input_file("issued.vive", directory, unified)
    refusals = []
    for name, ty in (("no-binding", "Box<Ticket>"), ("drop-in-override", "Box<Ticket>"),
                     ("fault-in-override", "Ticket")):
        bad = input_file(name + ".vive", directory, unified)
        p = subprocess.run([native, "export", bad, "boxed", "vive_boxed"], cwd=core, env=env, capture_output=True)
        diagnostic = f"'{ty}' has no implicit disposer"
        if p.returncode != 1 or p.stdout or diagnostic.encode() not in p.stderr:
            raise ValueError(f"{name}: {p.returncode} {p.stderr.decode()}")
        refusals.append(dict(input=name, status=p.returncode, diagnostic=diagnostic))
    references = []
    units = []
    for proc in ("boxed", "phantom"):
        unit = directory / f"{proc}-{slot}.c"
        unit.write_bytes(subprocess.check_output([native, "export", source, proc, "vive_" + proc], cwd=core, env=env))
        units.append(unit)
        for value in VALUES:
            expected = dict(status="ok", result=value if proc == "boxed" else 0)
            actual = json.loads(subprocess.check_output([native, "reference", source, proc, str(value)], cwd=core, env=env))
            if actual != expected:
                raise ValueError((proc, value, actual, expected))
            references.append(dict(procedure=proc, input=value, **actual))
    hosts = []
    flags = {
        "gcc-asan-ubsan": ["gcc", "-O1", "-g", "-fno-pie", "-no-pie", "-fsanitize=address,undefined"],
        "clang18-lto": ["clang-18", "-O3", "-flto", "-fuse-ld=gold"],
    }
    for label, cc in flags.items():
        exe = directory / label
        subprocess.run([*cc, "-I", core / "runtime", *units, HERE / "inputs/caller.c", "-o", exe], check=True)
        stdout = subprocess.check_output([exe], text=True).strip()
        if stdout != "12 selected calls matched":
            raise ValueError(stdout)
        hosts.append(dict(profile=label, calls=12, exe_bytes=exe.stat().st_size))
    return dict(references=references, refusals=refusals, hosts=hosts,
                emitted_bytes={unit.stem.removesuffix("-" + slot): unit.stat().st_size for unit in units})


def measure(core, env, directory, size, unified, breakdown=False):
    native = core / ".lake/build/bin/nativeC"
    source = input_file(f"aliases-{size}.vive", directory, unified)
    stem = f"scale-{size}"
    command = [native, "export", source, "drive0", "vive_drive"]
    timing = {}
    code, ir = count(command, directory, stem, env, cwd=core, timing=timing)
    if breakdown:
        timing["direct_process_seconds"] = direct(command, env, core, code)
    check_start = time.perf_counter()
    expected = (HERE / "inputs/original-drive.c").read_bytes()
    if unified:
        expected = expected.replace(b'#include "values.h"', b'#include "vive_core.h"')
    if code != expected:
        raise ValueError(f"{stem}: complete nominal export differs from its retained result")
    unit = directory / (stem + ".c")
    unit.write_bytes(code)
    shared = directory / (stem + ".so")
    subprocess.run(["clang-18", "-O3", "-fPIC", "-shared", "-I", core / "runtime", unit, "-o", shared],
                   check=True)
    drive = ctypes.CDLL(str(shared)).vive_drive
    word = ctypes.c_uint64
    drive.argtypes, drive.restype = (word, ctypes.POINTER(word)), ctypes.c_bool
    for value in VALUES:
        output = word(1234)
        if not drive(value, ctypes.byref(output)) or output.value != value:
            raise ValueError((size, value, output.value))
    timing["compile_and_check_export_seconds"] = time.perf_counter() - check_start
    return dict(records=size, ir=ir, export_bytes=len(code), native_calls=len(VALUES), timing=timing)
