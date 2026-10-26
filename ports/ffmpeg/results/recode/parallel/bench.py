"""Compare stock FFmpeg, archival serial Vive, and the two-worker Vive recoder."""
import argparse
import csv
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import statistics
import sys

PORT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(PORT))
from authoring.recode.bench_control import summary, timed
from reference import CACHE, RELEASE, REVISION, ROOT
from remux.check import good, same
from results.recode.bench import BLOCKS, CASES, SEED, command, qualify

SERIAL = "a096baad8cf1b459545ac04a481d6772cadd0fe6"
ARMS = ("stock", "serial", "parallel")
PAIRS = (("parallel","serial"), ("parallel","stock"), ("serial","stock"))


def queue_gate(log, expected_pts):
    starts, finishes, joins, puts, gets = {}, {}, [], [], []
    for line in log.splitlines():
        f = line.split()
        if f[:2] == ["VIVE_PARALLEL","worker"]:
            _, _, event, role, thread, ok = f
            same("parallel worker success", ok, "1")
            if event == "start":
                starts[role] = thread
            elif event == "finish":
                finishes[role] = thread
            elif event == "join":
                joins.append((role,thread))
        elif f[:3] in (["VIVE_PARALLEL","queue","put"], ["VIVE_PARALLEL","queue","get"]):
            item = int(f[3]), f[4], int(f[5])
            (puts if f[2]=="put" else gets).append(item)
    same("parallel worker roles", set(starts), {"decode","encode"})
    same("parallel distinct decoder/encoder threads", len(set(starts.values())), 2)
    same("both workers finished", finishes, starts)
    same("decoder thread joined", joins, [("decode", starts["decode"])])
    same("same owned frame crosses queue", gets, puts)
    same("complete FIFO handoffs in display order", [(i,pts) for i,_,pts in gets], list(enumerate(expected_pts)))
    return dict(distinct_workers=len(set(starts.values())), decoder_joined=True, fifo_frames=len(gets),
                distinct_frame_shells=len({p for _,p,_ in puts}))


def gate(bins, hooks, fixtures, scratch, env):
    serial = qualify(bins["stock"], bins["serial"], hooks["serial"], fixtures, scratch/"serial", env)
    pilot = qualify(bins["stock"], bins["parallel"], hooks["parallel"], fixtures, scratch/"parallel",
                    dict(env, VIVE_PARALLEL_TRACE="1"), match_decoder_drain=False)
    result = {}
    for name in CASES:
        s, p = serial[name], pilot[name]
        for key in ("fixture","source","output","compressed_payload_bytes","decoded_plane_bytes","premux_packets"):
            same(f"{name} shared {key}", p[key], s[key])
        result[name] = dict(fixture=s["fixture"], source=s["source"], output=s["output"],
                            compared_compressed_bytes=s["compressed_payload_bytes"],
                            compared_decoded_bytes=s["decoded_plane_bytes"], pre_mux_packets=s["premux_packets"],
                            pre_mux_fields=s["premux_fields"], worker_handoff=queue_gate(
                                (scratch/"parallel"/f"{name}-hooks.log").read_text(), p["source"]["display_pts"]),
                            decoder_drain_pts={arm:g["decoder_drain_pts"] for arm,g in (("serial",s),("parallel",p))},
                            encoder_drain_pts={"stock":s["stock_encoder_drain_pts"], "serial":s["vive_encoder_drain_pts"],
                                               "parallel":p["vive_encoder_drain_pts"]})
    return result


def describe(rows):
    cases = tuple(CASES)
    result = summary(rows, cases, ARMS, PAIRS)
    cpu_rows = [dict(r, wall_ns=r["child_user_ns"]+r["child_sys_ns"]) for r in rows]
    cpu = summary(cpu_rows, cases, ARMS, PAIRS)
    for name in cases:
        result[name]["child_cpu_ratios"] = cpu[name]["wall_ratios"]
        result[name]["median_cpu_over_wall"] = {arm:statistics.median(
            (r["child_user_ns"]+r["child_sys_ns"])/r["wall_ns"] for r in rows
            if r["arm"]==arm and r["workload"]==name) for arm in ARMS}
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("stock","serial","serial-hooks","parallel","parallel-hooks"):
        ap.add_argument("--"+name,type=Path,required=True)
    ap.add_argument("--fixtures",type=Path,default=CACHE/"recode-bench/regenerated-fixtures")
    ap.add_argument("--scratch",type=Path,default=CACHE/"parallel-bench/captures")
    ap.add_argument("--parallel-revision",required=True)
    ap.add_argument("--compiler-revision",required=True)
    ap.add_argument("--library-revision",required=True)
    ap.add_argument("--library-patch-revision",required=True)
    ap.add_argument("--gate",type=Path,required=True,help="write full media/worker gate before any timing")
    ap.add_argument("--measure",type=Path,help="write new timed JSON and raw TSV after admission")
    a = ap.parse_args()
    if a.measure and (a.measure.exists() or a.measure.with_suffix(".tsv").exists()):
        raise SystemExit("timing output already exists")
    bins = {k:getattr(a,k).resolve() for k in ARMS}
    hooks = {k:getattr(a,k+"_hooks").resolve() for k in ("serial","parallel")}
    env = {k:v for k,v in os.environ.items() if not k.startswith(("VIVE_","ASAN_","UBSAN_"))}
    banner = good([bins["stock"],"-version"]).stdout.decode().splitlines()[:3]
    assert f"version {RELEASE} " in banner[0]
    results = gate(bins,hooks,a.fixtures.resolve(),a.scratch,env)
    refs = dict(ffmpeg=REVISION, serial=SERIAL, parallel=a.parallel_revision, compiler=a.compiler_revision,
                hybrid_library=a.library_revision, library_patch=a.library_patch_revision)
    def path_label(path, role):
        return "$VIVE_ROOT/"+str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else "$"+role.upper()
    images = {k:dict(path=path_label(v,k),bytes=v.stat().st_size)
              for k,v in {**bins, **{k+"_hooks":v for k,v in hooks.items()}}.items()}
    a.gate.parent.mkdir(parents=True,exist_ok=True)
    a.gate.write_text(json.dumps(dict(revisions=refs,executables=images,workloads=results),indent=2)+"\n")
    print(f"Qualified {len(results)} workloads and {sum(v['worker_handoff']['fifo_frames'] for v in results.values())} FIFO pictures.",flush=True)
    if not a.measure:
        return
    a.measure.parent.mkdir(parents=True,exist_ok=True)
    raw = a.measure.with_suffix(".tsv")
    cmds = {(name,arm):command(exe,a.fixtures.resolve()/(name+".mkv")) for name in CASES for arm,exe in bins.items()}
    start_load, started = os.getloadavg(), datetime.now(timezone.utc).isoformat()
    rows = timed(cmds,env,tuple(CASES),ARMS)
    finished, end_load = datetime.now(timezone.utc).isoformat(), os.getloadavg()
    print(f"Measured processes completed {finished}.",flush=True)
    with raw.open("x",newline="") as file:
        t = csv.DictWriter(file,fieldnames=rows[0],delimiter="\t",lineterminator="\n")
        t.writeheader()
        t.writerows(rows)
    cpu = good(["sysctl","-n","machdep.cpu.brand_string"]).stdout.decode().strip()
    result = dict(revisions=refs,executables=images,platform=platform.platform(),cpu=cpu,logical_cpus=os.cpu_count(),
                  python=platform.python_version(),stock_banner=[s.replace(str(ROOT),"$VIVE_ROOT") for s in banner],
                  started_utc=started,finished_utc=finished,load_start=start_load,load_end=end_load,
                  scheduler="OS placement, unpinned",warmups_per_arm_per_workload=2,blocks=BLOCKS,seed=SEED,
                  order="Each of six arm permutations occurs four times per workload; workloads randomized per block.",
                  uncertainty="Paired median ratios, inclusive IQR and percentile 95% CI from 10,000 whole-block resamples within the six order groups.",
                  command_templates={arm:[str(x) for x in command(arm,"INPUT.mkv")] for arm in ARMS},
                  raw=raw.name,qualification=a.gate.name,summary=describe(rows))
    a.measure.write_text(json.dumps(result,indent=2)+"\n")


if __name__ == "__main__":
    main()
