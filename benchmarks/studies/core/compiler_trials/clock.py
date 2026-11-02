"""Time complete compiler processes in the original source and same-source null order."""
from itertools import permutations
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns, time_ns


def schedule(tags, blocks, cases, arms):
    orders = list(permutations("ANST"))
    for block in range(blocks):
        start = block % len(tags)
        visit = tags[start:] + tags[:start]
        if block % 2:
            visit.reverse()
        for tag in visit:
            if tag in cases:
                order = orders[(block + tags.index(tag)) % len(orders)]
                for slot, arm in enumerate(order):
                    if arm in arms:
                        yield block, tag, slot, arm


def image(path):
    stat = path.stat()
    return {"device": stat.st_dev, "inode": stat.st_ino, "bytes": stat.st_size, "mtime_ns": stat.st_mtime_ns}


def sibling(cpu):
    if cpu is None:
        return None
    path = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list")
    siblings = []
    for part in path.read_text().strip().split(","):
        start, _, end = part.partition("-")
        siblings.extend(range(int(start), int(end or start) + 1))
    return next((n for n in siblings if n != cpu), None)


def ticks(cpus):
    if not cpus:
        return {}
    names = {f"cpu{cpu}": cpu for cpu in cpus}
    output = {}
    for row in Path("/proc/stat").read_text().splitlines():
        fields = row.split()
        if fields[0] in names:
            counters = list(map(int, fields[1:9]))
            output[names[fields[0]]] = sum(counters) - counters[3] - counters[4]
    return output


def one(argv, cwd, expected, cpu, partner, expected_image):
    observed_cpus = [n for n in (cpu, partner) if n is not None]
    before = ticks(observed_cpus)
    start_utc = time_ns()
    start = perf_counter_ns()
    proc = subprocess.Popen(argv, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    running = None
    actual_cpu = None
    if sys.platform == "linux":
        running = image(Path(f"/proc/{proc.pid}/exe"))
        if running != expected_image:
            raise RuntimeError(f"Wrong compiler image for child {proc.pid}")
        if cpu is not None:
            affinity = os.sched_getaffinity(proc.pid)
            actual_cpu = int(Path(f"/proc/{proc.pid}/stat").read_text().rsplit(")", 1)[1].split()[36])
            if affinity != {cpu} or actual_cpu != cpu:
                raise RuntimeError(f"Child {proc.pid} ran on {actual_cpu} with affinity {affinity}")
    stderr = proc.communicate()[1]
    elapsed = perf_counter_ns() - start
    after = ticks(observed_cpus)
    if proc.returncode != expected:
        raise RuntimeError(f"{argv} exited {proc.returncode}: {stderr.decode(errors='replace')}")
    return {"pid": proc.pid, "start_utc_ns": start_utc, "wall_ns": elapsed, "status": proc.returncode,
            "cpu": actual_cpu, "observed_image": running, "worker_ticks": None if cpu is None else after[cpu] - before[cpu],
            "sibling_ticks": None if partner is None else after[partner] - before[partner]}
