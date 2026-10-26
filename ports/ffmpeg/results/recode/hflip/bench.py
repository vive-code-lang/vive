"""Qualify and compare two-worker Vive and stock FFmpeg with MPEG-4 decode, hflip and encode."""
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
from recode.stock_check import trace
from reference import CACHE, RELEASE, REVISION, ROOT
from remux.check import good, same
from results.encode.bench import examine
from results.recode.bench import BLOCKS, CASES, SEED, command, execute, hook_clocks, mv_payload
from results.recode.parallel.bench import queue_gate

ARMS = ("stock","vive")
PAIRS = (("vive","stock"),)


def filtered_command(exe, src, debug=False):
    cmd = command(exe, src, debug)
    i = cmd.index("-c:v")
    return [*cmd[:i], "-vf", "hflip", *cmd[i:]]


def reverse_display_rows(raw, width, height, count):
    # The decoder returns packed Y, then U, then V for each display picture.
    # The chroma planes have their own row width, including for odd dimensions.
    planes = ((width,height), ((width+1)//2,(height+1)//2), ((width+1)//2,(height+1)//2))
    frame_bytes = sum(w*h for w,h in planes)
    same("complete decoded frame extents", len(raw), frame_bytes*count)
    flipped = bytearray(len(raw))
    changed = [0,0,0]
    offset = 0
    for _ in range(count):
        for plane, (w,h) in enumerate(planes):
            for _ in range(h):
                row = raw[offset:offset+w]
                reflected = row[::-1]
                flipped[offset:offset+w] = reflected
                changed[plane] += reflected != row
                offset += w
    return bytes(flipped), dict(plane_order=["Y","U","V"], plane_bytes=[w*h*count for w,h in planes],
                                total_rows=[h*count for w,h in planes], changed_rows=changed)


def stage_reversed(stock, source, case, reversed_pixels, dest):
    w,h,n,rate_num,rate_den = case
    attrs = source["stream"]
    same("manual input chroma site", attrs["chroma_location"], "left")
    same("manual input color range", attrs["color_range"], "tv")
    y4m = dest.with_suffix(".y4m")
    size = len(reversed_pixels)//n
    with y4m.open("wb") as out:
        out.write(f"YUV4MPEG2 W{w} H{h} F{rate_num}:{rate_den} Ip A{attrs['sample_aspect_ratio']} C420mpeg2 XCOLORRANGE=LIMITED\n".encode())
        for i in range(n):
            out.write(b"FRAME\n")
            out.write(reversed_pixels[i*size:(i+1)*size])
    args = command(stock,y4m)
    args[args.index("matroska")] = "yuv4mpegpipe"
    with dest.open("wb") as out:
        execute(args,os.environ,out)


def equal_media(name, actual, expected):
    same(f"{name} stream, picture order and both packet clock views", actual[0], expected[0])
    same(f"{name} codec extradata", actual[1], expected[1])
    for i, (got, want) in enumerate(zip(actual[2],expected[2],strict=True)):
        same(f"{name} compressed packet {i}", got, want)
    same(f"{name} all decoded output pixels", actual[3], expected[3])


def stock_case(stock, case, src, dest, env):
    source = examine(stock,src,case)
    mirrored, details = reverse_display_rows(source[3],*case[:3])
    assert all(details["changed_rows"]), "the mirror must be observable in every plane"
    filtered = good([stock,"-v","error","-threads:v","1","-f","matroska","-i",src,
                     "-map","0:v:0","-vf","hflip","-fps_mode","passthrough","-pix_fmt","yuv420p",
                     "-threads:v","1","-f","rawvideo","pipe:1"]).stdout
    same("stock hflip raw output equals the independent row reversal", filtered,mirrored)
    manual = dest/"manual.mkv"
    stage_reversed(stock,source[0],case,mirrored,manual)
    with (dest/"stock.mkv").open("wb") as out:
        clocks = trace(execute(filtered_command(stock,src,True),env,out))
    direct = examine(stock,dest/"stock.mkv",case)
    equal_media("raw reversal replay",examine(stock,manual,case),direct)
    return source[0], direct, clocks, details


def qualify(stock, vive, hooks, fixtures, scratch, env):
    from recode.parallel_trace import inspect
    inputs = json.loads((fixtures/"fixtures.json").read_text())
    evidence = {}
    for name, case in CASES.items():
        dest = scratch/name
        dest.mkdir(parents=True,exist_ok=True)
        src = fixtures/(name+".mkv")
        same("official input container byte count",src.stat().st_size,inputs[name]["input_matroska_bytes"])
        same("official input geometry",list(case),inputs[name]["width_height_frames_fps_num_den"])
        source, direct, clocks, reversal = stock_case(stock,case,src,dest,env)
        trace_env = dict(env,VIVE_RECODE_TRACE="1",VIVE_ENCODE_TRACE="1",VIVE_TRANSCODE_TRACE="1",VIVE_PARALLEL_TRACE="1")
        with (dest/"vive.mkv").open("wb") as out:
            public_log = execute(filtered_command(vive,src),trace_env,out)
            assert not any(tag in public_log for tag in (b"VIVE_RECODE_FRAME",b"VIVE_PARALLEL",b"VIVE_ENCODE_TS"))
        equal_media("Vive filtered public",examine(stock,dest/"vive.mkv",case),direct)
        with (dest/"hooks.mkv").open("wb") as out:
            log = execute(filtered_command(hooks,src),trace_env,out)
        (dest/"hooks.log").write_bytes(log)
        same("filtered diagnostic payloads",mv_payload(stock,dest/"hooks.mkv"),b"".join(direct[2]))
        encoded_inputs, receives, writes, decoded, delayed = hook_clocks(log)
        same("complete decoder display times",decoded,source["display_pts"])
        same("encoder frame times",encoded_inputs,clocks["enc_in"])
        expected = [[*row[:3],n] for row,n in zip(clocks["enc_out"],direct[0]["packet_sizes"],strict=True)]
        same("encoder packet times, size and order",[row[:4] for row in receives],expected)
        same("submitted mux clocks",writes,clocks["mux"])
        decoded_log = log.decode()
        q = queue_gate(decoded_log,source["display_pts"])
        # The registered filter replaces the decoder's planes in its original
        # shell. Reuse the release's filter-aware ownership/retry checker.
        ownership = inspect(decoded_log, successful=True, hflip=True)
        filtered_pts = [int(line.split()[3]) for line in decoded_log.splitlines()
                        if line.startswith("VIVE_RECODE_FRAME hflip ")]
        same("one checked replacement per display picture",filtered_pts,source["display_pts"])
        q.update(checked_replacements=len(filtered_pts), encoder_send_attempts=len(ownership["attempts"]))
        evidence[name] = dict(fixture=inputs[name], source=source, output=direct[0], independent_reversal=reversal,
                              compressed_output_bytes=sum(map(len,direct[2])),decoded_output_bytes=len(direct[3]),
                              workers=q, encoder_clock_fields=["pts","dts","duration","bytes"],
                              encoder_clock_rows=expected,premux_fields=["pts","dts","duration","bytes"],premux=writes,
                              decoder_drain_pts=delayed,encoder_drain_pts={"vive":[r[0] for r in receives if r[-1]],
                              "stock":[r[0] for r in clocks["enc_out"] if r[-1]=="drain"]})
    return evidence


def analyze(rows):
    names = tuple(CASES)
    wall = summary(rows,names,ARMS,PAIRS)
    cpu_rows = [dict(r,wall_ns=r["child_user_ns"]+r["child_sys_ns"]) for r in rows]
    cpu = summary(cpu_rows,names,ARMS,PAIRS)
    for name in names:
        wall[name]["cpu_ratios"] = cpu[name]["wall_ratios"]
        wall[name]["median_cpu_over_wall"] = {a:statistics.median(
            (r["child_user_ns"]+r["child_sys_ns"])/r["wall_ns"] for r in rows
            if r["arm"]==a and r["workload"]==name) for a in ARMS}
    return wall


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for opt in ("stock","vive","hooks"):
        p.add_argument("--"+opt,type=Path,required=True)
    for opt in ("revision","compiler-revision","library-revision","library-patch-revision"):
        p.add_argument("--"+opt,required=True)
    p.add_argument("--fixtures",type=Path,default=CACHE/"recode-bench/regenerated-fixtures")
    p.add_argument("--scratch",type=Path,default=CACHE/"filtered-m5-workload/captures")
    p.add_argument("--gate",type=Path,required=True)
    p.add_argument("--measure",type=Path,help="write new timed JSON and raw TSV after full admission")
    a = p.parse_args()
    if a.measure and (a.measure.exists() or a.measure.with_suffix(".tsv").exists()):
        raise SystemExit("timing output already exists")
    programs = {"stock":a.stock.resolve(),"vive":a.vive.resolve()}
    hooks = a.hooks.resolve()
    env = {k:v for k,v in os.environ.items() if not k.startswith(("VIVE_","ASAN_","UBSAN_"))}
    version = good([programs["stock"],"-version"]).stdout.decode().splitlines()[:3]
    assert f"version {RELEASE} " in version[0], version
    results = qualify(programs["stock"],programs["vive"],hooks,a.fixtures.resolve(),a.scratch,env)
    refs = dict(ffmpeg=REVISION,vive=a.revision,compiler=a.compiler_revision,hybrid_library=a.library_revision,
                image2_patch=a.library_patch_revision)
    images = {k:dict(bytes=v.stat().st_size, path="$VIVE_ROOT/"+str(v.relative_to(ROOT)) if v.is_relative_to(ROOT) else "$"+k.upper())
              for k,v in {**programs,"hooks":hooks}.items()}
    a.gate.parent.mkdir(parents=True,exist_ok=True)
    a.gate.write_text(json.dumps(dict(revisions=refs,executables=images,workloads=results),indent=2)+"\n")
    print(f"Admitted {sum(r['workers']['fifo_frames'] for r in results.values())} filtered pictures.",flush=True)
    if not a.measure:
        return
    a.measure.parent.mkdir(parents=True,exist_ok=True)
    cmds = {(n,arm):filtered_command(exe,a.fixtures.resolve()/(n+".mkv")) for n in CASES for arm,exe in programs.items()}
    start_load, start = os.getloadavg(), datetime.now(timezone.utc).isoformat()
    rows = timed(cmds,env,tuple(CASES),ARMS)
    end, end_load = datetime.now(timezone.utc).isoformat(), os.getloadavg()
    print(f"Measured processes finished {end}.",flush=True)
    raw = a.measure.with_suffix(".tsv")
    with raw.open("x",newline="") as out:
        w = csv.DictWriter(out,fieldnames=rows[0],delimiter="\t",lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    host = dict(platform=platform.platform(),cpu=good(["sysctl","-n","machdep.cpu.brand_string"]).stdout.decode().strip(),
                python=platform.python_version(),logical_cpus=os.cpu_count(),placement="OS default")
    report = dict(revisions=refs,executables=images,stock_banner=[s.replace(str(ROOT),"$VIVE_ROOT") for s in version],
                  host=host,started_utc=start,finished_utc=end,load_start=start_load,load_end=end_load,seed=SEED,
                  warmups_per_arm_workload=2,blocks=BLOCKS,raw=raw.name,gate=a.gate.name,
                  order="12 AB and 12 BA per input; blocks use a seeded shuffle of workload and arm order.",
                  timing="Whole fresh process through exit, with nonseekable Matroska stdout redirected to the null device.",
                  intervals="Inclusive IQR and 95% percentile bootstrap interval, 10000 paired-block resamples stratified by arm order.",
                  command_templates={a:[str(x) for x in filtered_command(a,"INPUT.mkv")] for a in ARMS},summary=analyze(rows))
    a.measure.write_text(json.dumps(report,indent=2)+"\n")


if __name__ == "__main__":
    main()
