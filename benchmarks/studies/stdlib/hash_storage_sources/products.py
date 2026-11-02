"""Reissue each original checked procedure and build its independent native control."""
from contextlib import contextmanager
import fcntl
from functools import cache
import gzip
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BEFORE = "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
AFTER = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
FLAGS = ["-O3", "-march=x86-64-v3"]


@cache
def source():
    return json.load(gzip.open(HERE / "sources.json.gz"))


@contextmanager
def locked(directory):
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / ".build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def issuer(options, pin):
    if options.issuers:
        if options.issuers.is_file():
            return Path(json.loads(options.issuers.read_text())[pin]["core"])
        return options.issuers / pin / "core"
    sys.path.insert(0, str(HERE.parents[3]))
    from benchmarks.studies.stdlib.stable_retain.prepare import stage_issuer
    directory = options.cache / "issuers" / pin
    with locked(directory):
        core = stage_issuer(options.repo, directory, pin, {})
        if not (core / ".lake/build/bin/nativeC").is_file():
            subprocess.run([options.lake, "build", "nativeC"], cwd=core, check=True)
    return core


def rust_library(options, directory, spec):
    oid = spec["files"][spec["entry"]]
    flags = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3"]
    if spec["panic_abort"]:
        flags.append("-Cpanic=abort")
    target = options.cache / "rust" / (oid + ("-abort" if spec["panic_abort"] else "-unwind"))
    with locked(target):
        library = target / "libstock.a"
        configuration = json.dumps([options.rustc, flags])
        stamp = target / "options.json"
        if not library.exists() or not stamp.exists() or stamp.read_text() != configuration:
            subprocess.run([options.rustc, *flags, directory / spec["entry"], "-o", library], check=True)
            stamp.write_text(configuration)
    return library


def compile_one(options, provider, spec):
    directory = options.cache / "products" / options.edition / provider
    pin = {"before": BEFORE, "after": AFTER}.get(options.edition, spec["issuer"])
    core = issuer(options, pin) if spec["language"] == "vive" else None
    configuration = json.dumps([spec, pin, str(core), options.cc, options.cxx, options.rustc], sort_keys=True)
    with locked(directory):
        program = directory / "program"
        stamp = directory / "options.json"
        if program.is_file() and stamp.is_file() and stamp.read_text() == configuration:
            return program
        for path, key in spec["files"].items():
            target = directory / path
            target.parent.mkdir(parents=True, exist_ok=True)
            data = source()["blobs"][key]
            if options.edition == "after" and target.suffix == ".vive":
                data = re.sub(r"(?m)^import storage[ \t]*\n", "", data)
            target.write_text(data)
        entry = directory / spec["entry"]
        driver = directory / spec["driver"]
        unit = directory / "issued.c"
        obj = directory / "implementation.o"
        cc = [options.cc, *FLAGS, "-std=c11"]
        language = spec["language"]
        if core:
            command = [core / ".lake/build/bin/nativeC", "export", entry, spec["procedure"], spec["export"]]
            if spec.get("trusted"):
                command.extend(["--trust-foreign-module", entry])
            with unit.open("wb") as output:
                subprocess.run(command, check=True, stdout=output)
            cc += ["-I", core / "runtime"]
        runtime = [core / "runtime/runtime.c"] if core and options.edition != "original" else []
        if spec["kind"] == "policy":
            if language == "rust":
                library = rust_library(options, directory, spec)
                libraries = [library, "-ldl", "-lm", "-pthread"] if spec["panic_abort"] else [library, "-ldl", "-lpthread", "-lm"]
                command = [*cc, "-DPROFILE", f"-DSTOCK_MODE={spec['mode']}", driver, *libraries]
            else:
                command = [*cc, "-DPROFILE", unit, driver, *runtime]
            subprocess.run([*command, "-o", program], check=True)
        else:
            driver_object = directory / "driver.o"
            definitions = ["-D" + name for name in spec.get("driver_defines", [])]
            subprocess.run([*cc, *definitions, "-c", driver, "-o", driver_object], check=True)
            if language == "cpp":
                subprocess.run([options.cxx, *FLAGS, "-std=c++20", "-c", entry, "-o", obj], check=True)
                link = [options.cxx]
            else:
                subprocess.run([*cc, "-c", unit, "-o", obj], check=True)
                link = cc if runtime else [options.cc]
            subprocess.run([*link, driver_object, obj, *runtime, "-o", program], check=True)
        stamp.write_text(configuration)
    return program


def build(options, providers):
    return {name: compile_one(options, name, source()["programs"][name]) for name in sorted(providers)}
