"""Time matched full FFmpeg D-Cinema stream-copy runs on complete source packets."""
import argparse
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import time

def cpu_times():
    used=resource.getrusage(resource.RUSAGE_CHILDREN)
    return used.ru_utime+used.ru_stime

def ticks(cpu):
    values=next(line for line in Path("/proc/stat").read_text().splitlines() if line.startswith(f"cpu{cpu} ")).split()[1:]
    values=list(map(int,values[:8]))
    return sum(values),values[3]+values[4]

def bench(root, source, work, cpu, rounds):
    work.mkdir(parents=True,exist_ok=True)
    os.sched_setaffinity(0,{cpu})
    siblings=Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text().strip()
    sibling=next((n for n in range(os.cpu_count()) if n!=cpu and Path(f"/sys/devices/system/cpu/cpu{n}/topology/thread_siblings_list").read_text().strip()==siblings),cpu)
    real=source.read_bytes()
    packet=real[:4+int.from_bytes(real[:2],"big")]
    summary=[]
    for count in (2,466):
        path=work/f"{count}.302"
        path.write_bytes(packet*count)
        def job(arm):
            start=time.perf_counter_ns()
            used=cpu_times()
            subprocess.run([root/arm/"ffmpeg","-nostdin","-v","error","-y","-f","daud","-i",path,
                            "-map","0:a","-c:a","copy","-f","daud",os.devnull],check=True)
            return {"wall_ns":time.perf_counter_ns()-start,"cpu_s":cpu_times()-used}
        for arm in ("stock","vive"):
            job(arm)
        start=ticks(sibling)
        trials=[]
        for i in range(rounds):
            order=("stock","vive") if i%2==0 else ("vive","stock")
            pair={"order":list(order)}
            for arm in order:pair[arm]=job(arm)
            trials.append(pair)
        end=ticks(sibling)
        ratios=[row["vive"]["cpu_s"]/row["stock"]["cpu_s"] for row in trials]
        summary.append({"packets":count,"wire_bytes":path.stat().st_size,"cpu":cpu,"sibling":sibling,
                        "sibling_total_idle_ticks":[end[0]-start[0],end[1]-start[1]],"pairs":trials,
                        "paired_cpu_ratio_median":statistics.median(ratios),"paired_cpu_ratio_quartiles":statistics.quantiles(ratios,n=4,method="inclusive"),
                        "stock_cpu_s_median":statistics.median(row["stock"]["cpu_s"] for row in trials),
                        "vive_cpu_s_median":statistics.median(row["vive"]["cpu_s"] for row in trials)})
    return summary
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("build","official","work","report"):
        p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--cpu",type=int,required=True)
    p.add_argument("--rounds",type=int,default=30)
    a=p.parse_args()
    results=bench(a.build.resolve(),a.official.resolve(),a.work.resolve(),a.cpu,a.rounds)
    a.report.write_text(json.dumps(results,indent=2)+"\n")
    print([(row["wire_bytes"],row["paired_cpu_ratio_median"],row["sibling_total_idle_ticks"]) for row in results])
