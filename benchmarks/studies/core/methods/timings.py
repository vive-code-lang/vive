"""Record process wall time separately from its guest-instruction measurement."""
import os
from pathlib import Path
import subprocess
import time


def physical_cpus():
    selected = {}
    for cpu in sorted(os.sched_getaffinity(0)):
        topology = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology")
        key = ((topology / "physical_package_id").read_text(), (topology / "core_id").read_text())
        selected.setdefault(key, cpu)
    return list(selected.values())


def direct(argv, env, cwd, expected):
    start = time.perf_counter()
    observed = subprocess.check_output(argv, env=env, cwd=cwd)
    elapsed = time.perf_counter() - start
    if observed != expected:
        raise ValueError("direct and counted process outputs differ")
    return elapsed


def startup(executable, env, cwd, output, marked):
    """Both no-argument invocations initialize the same executable and return its usage status."""
    start = time.perf_counter()
    bare = subprocess.run([executable], env=env, cwd=cwd, capture_output=True)
    direct_seconds = time.perf_counter() - start
    label = "marked" if marked else "whole"
    command = ["valgrind", "--tool=callgrind", "--cache-sim=no", "--branch-sim=no",
               "--callgrind-out-file=" + str(output / (label + "-startup.callgrind")),
               "--log-file=" + str(output / (label + "-startup.log"))]
    if marked:
        command.append("--instr-atstart=no")
    start = time.perf_counter()
    counted = subprocess.run([*command, executable], env=env, cwd=cwd, capture_output=True)
    counted_seconds = time.perf_counter() - start
    if (bare.returncode, bare.stdout) != (counted.returncode, counted.stdout):
        raise ValueError("the startup probes returned different usage results")
    return dict(status=bare.returncode, direct_seconds=direct_seconds, callgrind_seconds=counted_seconds)
