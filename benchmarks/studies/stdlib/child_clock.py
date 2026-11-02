"""Observe one checked child clock, including its region and whole-child CPU admission."""
from pathlib import Path
import os
import resource
import subprocess
import time

MASK = (1 << 64) - 1


def cpu_ticks(cpu):
    if cpu is None:
        return None, None
    fields = next(line.split()[1:9] for line in Path("/proc/stat").read_text().splitlines()
                  if line.startswith(f"cpu{cpu} "))
    user, nice, system, idle, waiting, irq, softirq, steal = map(int, fields)
    return user + nice + system + irq + softirq + steal, idle + waiting


def busy(cpu):
    return cpu_ticks(cpu)[0]


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def observe(args, executable, case, calls, gold, *, process=False):
    start_busy, start_cpu = busy(args.sibling), child_cpu()
    argv = [str(executable), *map(str, case), str(calls)]
    if process:
        start_utc = time.time_ns()
    start = time.monotonic_ns()
    proc = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if process:
        affinity = sorted(os.sched_getaffinity(proc.pid))
    output, errors = proc.communicate()
    wall = time.monotonic_ns() - start
    if process:
        end_utc = time.time_ns()
    cpu = round((child_cpu() - start_cpu) * 1e9)
    end_busy = busy(args.sibling)
    if proc.returncode or errors: raise RuntimeError((executable, proc.returncode, errors[-700:]))
    checksum, elapsed = map(int, output.split())
    if checksum != (gold * calls & MASK) or elapsed <= 0: raise RuntimeError((executable, case, checksum, gold))
    row = {"calls": calls, "digest_sum": checksum, "region_ns": elapsed, "child_cpu_ns": cpu,
            "child_wall_ns": wall, "cpu_wall": cpu / wall, "sibling_before": start_busy,
            "sibling_after": end_busy, "sibling_ticks": end_busy - start_busy if start_busy is not None else 0}
    if process:
        row.update(pid=proc.pid, argv=argv, status=proc.returncode, affinity=affinity,
                   stdout=output.decode(), stderr=errors.decode(), start_utc_ns=start_utc, end_utc_ns=end_utc)
    return row
