"""Sample CPU time of the actual command's Darwin threads, outside all speed measurements."""
import argparse
import ctypes as C
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from results.recode.diagnostics.bench import FIXTURES, OFFICIAL, environment, paths, recode, tsv


# sys/proc_info.h, PROC_PIDLISTTHREADS and PROC_PIDTHREADINFO. This read-only
# interface uses per-process pthread handles. Export only local ordinals.
class ThreadInfo(C.Structure):
    _fields_ = [("user",C.c_uint64),("system",C.c_uint64),
                *((k,C.c_int32) for k in ("cpu_usage","policy","run_state","flags",
                                         "sleep_time","priority","priority_base","priority_max")),
                ("name",C.c_char * 64)]


procinfo = C.CDLL("/usr/lib/libproc.dylib").proc_pidinfo
procinfo.argtypes = [C.c_int, C.c_int, C.c_uint64, C.c_void_p, C.c_int]
procinfo.restype = C.c_int


def snapshot(pid):
    # The measured commands have one thread per codec stage and a bounded
    # number of auxiliary threads. Refuse a truncated list.
    handles = (C.c_uint64*256)()
    n = procinfo(pid,6,0,C.byref(handles),C.sizeof(handles))
    assert n != C.sizeof(handles), "truncated list of live threads"
    if n <= 0:
        return []
    rows = []
    for handle in handles[:n//C.sizeof(C.c_uint64)]:
        t = ThreadInfo()
        if procinfo(pid,5,handle,C.byref(t),C.sizeof(t)) == C.sizeof(t):
            rows.append((handle, t.name.decode(errors="replace"), t.user, t.system, t.run_state))
    return rows


def sample(cmd, block, position, arm):
    ids, rows = {}, []
    start = time.perf_counter_ns()
    with subprocess.Popen(cmd, stdin=subprocess.DEVNULL,stdout=subprocess.DEVNULL,
                          stderr=subprocess.PIPE,env=environment()) as p:
        count = 0
        while p.poll() is None:
            begin = time.perf_counter_ns()-start
            threads = snapshot(p.pid)
            end = time.perf_counter_ns()-start
            count += 1
            for handle, name, user, system, state in threads:
                tid = ids.setdefault(handle,len(ids)+1)
                rows.append(dict(block=block,position=position,arm=arm,snapshot=count,thread=tid,name=name,
                    begin_ns=begin,end_ns=end,user_ns=user,system_ns=system,run_state=state))
            time.sleep(.004)
        if p.returncode:
            raise RuntimeError(p.stderr.read().decode(errors="replace"))
    assert count >= 4 and rows
    return rows


def overlaps(rows):
    # Darwin charges thread time in bursts. Use endpoints that span the
    # shared worker lifetime, not individual four-millisecond intervals.
    snapshots = {}
    by_thread = {}
    for r in rows:
        snapshots.setdefault(r["snapshot"],[]).append(r)
        by_thread.setdefault(r["thread"],[]).append(r)

    def cpu(r):
        return r["user_ns"] + r["system_ns"]

    longest = max(by_thread.values(), key=lambda rs:cpu(rs[-1])-cpu(rs[0]))
    first, last = longest[0], longest[-1]
    wall = last["end_ns"]-first["begin_ns"]
    active = cpu(last)-cpu(first)
    name = next((r["name"] for r in longest if r["name"]), "(unnamed)")
    result = dict(snapshots=len(snapshots), maximum_live_threads=max(map(len,snapshots.values())),
                  most_active_thread=name, most_active_thread_snapshots=len(longest),
                  most_active_thread_outer_wall_ms=wall/1e6, most_active_thread_cpu_ms=active/1e6,
                  most_active_thread_cpu_per_wall=active/wall)
    codec = [{r["name"][:3]:r for r in group if r["name"].startswith(("dec","enc"))}
             for group in snapshots.values()]
    common = [g for g in codec if len(g)==2]
    if common:
        first, last = common[0], common[-1]
        span = last["dec"]["end_ns"] - first["dec"]["begin_ns"]
        deltas = {name:cpu(last[name])-cpu(first[name]) for name in ("dec","enc")}
        result["shared_codec_lifetime"] = dict(snapshots=len(common), outer_wall_ms=span/1e6,
            decoder_cpu_ms=deltas["dec"]/1e6, encoder_cpu_ms=deltas["enc"]/1e6,
            combined_cpu_per_wall=sum(deltas.values())/span, cpu_above_wall_ms=(sum(deltas.values())-span)/1e6)
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fixtures",type=Path,default=FIXTURES)
    p.add_argument("--run",type=Path,required=True)
    a=p.parse_args()
    official=json.loads(OFFICIAL.read_text())
    programs=paths(official)
    start=datetime.now(timezone.utc).isoformat()
    rows=[]; stats=[]
    for block,order in enumerate([("stock","vive"),("vive","stock")]*2,1):
        for position,arm in enumerate(order,1):
            raw=sample(recode(programs[arm], a.fixtures/"large.mkv"),block,position,arm)
            stats.append({"block":block,"arm":arm,**overlaps(raw)}); rows+=raw
    tsv(rows,a.run.with_suffix(".tsv"))
    a.run.write_text(json.dumps(dict(started_utc=start,ended_utc=datetime.now(timezone.utc).isoformat(),
        public_revision=official["public_revision"],fixture="large.mkv from same official cohort",
        target="unmodified timed public and stock binaries, stdout /dev/null",
        sample="Darwin proc_pidinfo every 4ms between reads, exporting per-thread cumulative user/system ns and run state",
        cpu_window="For named decoder and encoder use first-to-last shared snapshots, with wall from beginning of first read through end of last. Four-ms individual counter changes may be batched by Darwin.",
        stats=stats,rows=len(rows),raw=a.run.with_suffix(".tsv").name),indent=2)+"\n")


if __name__=="__main__":
    main()
