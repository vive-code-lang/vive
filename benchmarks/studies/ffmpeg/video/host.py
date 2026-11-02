# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Host and sibling-activity observations shared by the bounded video products."""
from pathlib import Path
import os
import platform
import subprocess


def read(path):
    file=Path(path)
    return file.read_text().strip() if file.is_file() else None


def cpu_ids(value):
    ids=[]
    for part in value.split(","):
        ends=[int(v) for v in part.split("-")]
        ids.extend(range(ends[0],ends[-1]+1))
    return ids


def host(cpu, cc):
    info={"host":platform.node(),"architecture":platform.machine(),"kernel":platform.release(),
          "compiler":subprocess.check_output([cc,"--version"],text=True).splitlines()[0],"cpu":cpu}
    if platform.system()=="Linux":
        info["cpu_model"]=next(line.split(":",1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                               if line.startswith(("model name","Hardware")))
        info["allowed_cpus"]=sorted(os.sched_getaffinity(0))
    if cpu is not None:
        t=Path(f"/sys/devices/system/cpu/cpu{cpu}/topology")
        info["core_id"]=read(t/"core_id")
        info["physical_package_id"]=read(t/"physical_package_id")
        group=read(t/"thread_siblings_list")
        info["siblings"]=[n for n in cpu_ids(group) if n!=cpu] if group else []
        info["governor"]=read(f"/sys/devices/system/cpu/cpu{cpu}/cpufreq/scaling_governor")
    return info


def ticks(cpus):
    if not cpus:
        return {}
    rows={line.split()[0]:line.split()[1:9] for line in Path("/proc/stat").read_text().splitlines() if line.startswith("cpu")}
    return {cpu:(sum(map(int,rows[f"cpu{cpu}"])),int(rows[f"cpu{cpu}"][3])+int(rows[f"cpu{cpu}"][4])) for cpu in cpus}


def activity(before, after):
    return {str(cpu):{"total_ticks":after[cpu][0]-start[0],"idle_ticks":after[cpu][1]-start[1]}
            for cpu,start in before.items()}


def idle_enough(activity, floor):
    return all(not v["total_ticks"] or v["idle_ticks"]>=floor*v["total_ticks"] for v in activity.values())
