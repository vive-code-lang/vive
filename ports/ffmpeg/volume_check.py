"""Check and time checked fixed S16 volume through the pinned FFmpeg filter graph."""

import argparse
import csv
import ctypes
import itertools
import json
import math
import os
from pathlib import Path
import platform
import random
import shlex
import statistics
import struct
import subprocess
import sys
import tempfile

PORT = Path(__file__).resolve().parent
UP = PORT / "upstream"
sys.path.insert(0, str(PORT))
from fixtures import REVISION, bench_input, compare_bytes

BUILDS = PORT.parents[1] / ".research-cache/ffmpeg/vive-volume-substitution"
GAINS = [0, 1, 127, 128, 129, 255, 256, 257, 384, 512, 32767, 65535, 65536,
         0xffffff, 0x1000000, 0x1000001, 0x7fffffff]
DOMAIN = bench_input("s16le", 65536)


def model(data, gain):
    scaled = []
    for (sample,) in struct.iter_unpack("<h", data):
        # Upstream passes this Q8 result to av_clip_int16(int), including at
        # gains for which the rounded product exceeds the signed i32 range.
        value = ((sample * gain + 128) // 256) & 0xffffffff
        if value >= 0x80000000:
            value -= 1 << 32
        scaled.append(max(-32768, min(32767, value)))
    return struct.pack(f"<{len(scaled)}h", *scaled)


def cli(exe, src, expr, *, channels=1, filters=(), precision="fixed", replaygain="drop", env=None):
    graph = ",".join([*filters, f"volume=volume={expr}:precision={precision}:replaygain={replaygain}"])
    return subprocess.run([exe, "-nostdin", "-v", "error", "-f", "s16le", "-ar", "48000", "-ac",
                           str(channels), "-i", "pipe:0", "-filter_threads", "1", "-af", graph,
                           "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"], input=src,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)


def output(run):
    if run.returncode:
        raise RuntimeError(run.stderr.decode(errors="replace"))
    return run.stdout


def native_kernel(builds, work, cc):
    shared = work / "volume.so"
    subprocess.run([*cc, "-dynamiclib" if sys.platform == "darwin" else "-shared",
                    builds / "link/volume_s16le.o", "-o", shared], check=True)
    fn = ctypes.CDLL(str(shared)).vive_volume_s16le
    fn.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
    fn.restype = ctypes.c_bool

    def apply(src, gain, ok=True):
        # Unaligned samples, bytes immediately outside the view, and a sentinel
        # output exercise the actual host boundary on success and refusal.
        buf = ctypes.create_string_buffer(b"\xa5" + src + b"\x5a", len(src) + 2)
        count = ctypes.c_uint64(0xdeadbeef)
        accepted = fn(ctypes.byref(buf, 1), len(src), gain, ctypes.byref(count))
        assert accepted == ok and count.value == (len(src) if ok else 0xdeadbeef)
        assert buf.raw[:1] == b"\xa5" and buf.raw[-1:] == b"\x5a"
        data = buf.raw[1:-1]
        if not ok:
            assert data == src
        return data
    return apply


def api_binaries(builds, work, cc):
    bins = {}
    for mode in ("stock", "vive"):
        build, src = builds / mode, builds / ("src-" + mode)
        cfg = dict(line.split("=", 1) for line in (build/"ffbuild/config.mak").read_text().splitlines()
                   if "=" in line and not line.startswith("#"))
        libs = ("avfilter", "swresample", "avutil")
        exe = work / ("volume-api-" + mode)
        cmd = [*cc, "-std=c11", "-O3", "-I" + str(build), "-I" + str(src), UP / "volume_api.c",
               *[build / (f"lib{lib}/lib{lib}.a") for lib in libs], "-L" + str(builds/"link")]
        for lib in libs:
            cmd += shlex.split(cfg["EXTRALIBS-" + lib])
        subprocess.run([*cmd, "-o", exe], check=True)
        bins[mode] = exe
    return bins


def api(exe, fmt, ch, size, shared, gain, cycles, src, dst=None):
    cmd = [exe, fmt, str(ch), str(size), str(gain), str(shared), str(cycles), src]
    if dst:
        cmd.append(dst)
    ns, frames, samples = map(int, subprocess.check_output(cmd).split())
    total = src.stat().st_size // 2 * cycles
    assert samples == total and frames == total // (ch * size)
    return ns, frames, samples


def reference_model(work, lake, gains, volume_source, reference_core):
    # Read the independently decoded FFmpeg PCM instead of regenerating expected
    # samples in Lean; the checker and reference evaluator execute volume.vive.
    source = work / "volume_reference.lean"
    source.write_text('''import Vive.Core.Check
import Vive.Core.Run
open Vive.Core
def main (args : List String) : IO Unit := do
  let file :: dir :: gains := args | throw <| .userError "source, workdir and gains"
  let base := System.FilePath.mk dir
  let p ← Vive.Compiler.load file
  let pcm ← IO.FS.readBinFile (base / "domain.pcm")
  for g in gains do
    let some gain := g.toNat? | throw <| .userError "bad gain"
    let expected ← IO.FS.readBinFile (base / (g ++ ".pcm"))
    let mut offset := 0
    while offset < pcm.size do
      let block := pcm.extract offset (offset + 512)
      let (r, data) ← IO.ofExcept (runHostObserved p "volume_s16le" [.mutbytes block, .word gain.toUInt64])
      unless r.ok && r.word == some block.size.toUInt64 && r.allocationsAttempted == 0 &&
        data[0]!.data == (expected.extract offset (offset + block.size)).data do
        throw <| .userError s!"gain {gain} at byte {offset}"
      offset := offset + block.size
  IO.println s!"Checked reference matched FFmpeg over {gains.length} complete S16 domains."
''')
    subprocess.run([lake, "env", "lean", "--run", source, volume_source, work,
                    *map(str, gains)], cwd=reference_core, check=True)


def negative_control(builds, work, cc, formats):
    # Interpose the plane worker. Keep the checked frame and control workers
    # in the actual FFmpeg graph, including their handling of a refused plane.
    lines = subprocess.check_output(["make", "-snW", "libavfilter/libavfilter.a", "V=1", "ffmpeg_g"],
                                    cwd=builds/"vive", text=True).splitlines()
    links = [shlex.split(x) for x in lines if " -o ffmpeg_g " in x and "-lvive_volume" in x]
    assert len(links) == 1
    obj, exe = work/"refusal.o", work/"volume-refusal"
    subprocess.run([*cc, "-std=c11", "-I", UP, "-c", UP/"volume_refusal.c", "-o", obj], check=True)
    link = links[0]
    link[link.index("ffmpeg_g")] = str(exe)
    link.insert(link.index("-lvive_volume"), str(obj))
    subprocess.run(link, cwd=builds/"vive", check=True)
    controls = []
    original = DOMAIN[:6144]
    for fmt, call in (("s16",1),("s16p",1),("s16p",2)):
        for mode in ("refuse","short"):
            env = dict(os.environ,VIVE_VOLUME_PROBE=mode,VIVE_VOLUME_PLANE=str(call))
            r = cli(exe,original,"1.5",channels=2,filters=["aformat=sample_fmts="+fmt],env=env)
            marker = f"Vive volume probe {mode} call {call} gain 384".encode()
            assert r.returncode and not r.stdout and marker in r.stderr, (fmt,call,r.returncode,r.stderr)
            controls.append([fmt,call,mode])
    for precision, replay, fmt in formats:
        env = dict(os.environ, VIVE_VOLUME_PROBE="refuse", VIVE_VOLUME_PLANE="1")
        run = cli(exe,original,"1.5",channels=2,filters=["aformat=sample_fmts="+fmt],
                  precision=precision,replaygain=replay,env=env)
        assert run.returncode and not run.stdout and b"Vive volume probe refuse call 1" in run.stderr
    for factor in ("0","-0.5","1"):
        env = dict(os.environ,VIVE_VOLUME_PROBE="refuse",VIVE_VOLUME_PLANE="1")
        r = cli(exe,original,factor,channels=2,filters=["aformat=sample_fmts=s16"],env=env)
        assert not r.returncode and b"Vive volume probe" not in r.stderr
    return controls


def big_endian_control(builds, work, cc):
    exe = work / "volume-big-endian"
    subprocess.run([*cc, "-std=c11", "-O2", "-I" + str(builds/"vive"),
                    "-I" + str(builds/"src-vive"), "-I" + str(UP), UP/"volume_endian.c",
                    builds/"link/libvive_volume.a", "-lm", "-o", exe], check=True)
    subprocess.run([exe], check=True)


def fate_cases(builds):
    for mode in ("stock","vive"):
        cwd = builds / mode
        subprocess.run(["make", "-j8", "fate-filter-volume"], cwd=cwd, check=True)
        if not (cwd/"tests/data/fate/filter-volume.rep").exists():
            raise RuntimeError(f"missing executed FATE receipt under {cwd}")
    return "fate-filter-volume"


def check(builds, work, cc, lake, volume_source, reference_core):
    bins = api_binaries(builds, work, cc)
    ff = {name:builds/name/"ffmpeg" for name in bins}
    kernel = native_kernel(builds, work, cc)
    (work / "domain.pcm").write_bytes(DOMAIN)
    for gain in GAINS:
        want = output(cli(ff["stock"], DOMAIN, f"{gain}/256"))
        compare_bytes(f"model Q8 {gain}", model(DOMAIN, gain), want)
        compare_bytes(f"native Q8 {gain}", kernel(DOMAIN, gain), want)
        compare_bytes(f"hybrid Q8 {gain}", output(cli(ff["vive"], DOMAIN, f"{gain}/256")), want)
        (work/f"{gain}.pcm").write_bytes(want)
    kernel(b"\x00\x80\xcc", 384, ok=False)
    kernel(b"\x00\x80", 0x80000000, ok=False)
    kernel(b"", 384)
    factors = {"0.001953125":1, "0.498046875":128, "1.5":384, "-0.5":0}
    for expr, gain in factors.items():
        stock = output(cli(ff["stock"], DOMAIN, expr))
        compare_bytes(expr, output(cli(ff["vive"], DOMAIN, expr)), stock)
        compare_bytes(expr + " integer gain", stock, model(DOMAIN, gain))
    if lake:
        reference_model(work, lake, GAINS, volume_source, reference_core)
    graph_cases = []
    for fmt, channels, packet, shared in itertools.product(("s16", "s16p"), (1, 2, 6), (17, 160, 4096), (0, 1)):
        src = work/"graph.pcm"; data=bench_input("s16le", packet*channels*7); src.write_bytes(data)
        outputs = []
        for mode in bins:
            target=work/(mode+".pcm"); api(bins[mode], fmt, channels, packet, shared, 384, 0, src, target)
            outputs.append(target.read_bytes())
        compare_bytes(f"{fmt}/{channels}/{packet}/{shared}", outputs[1], outputs[0])
        compare_bytes("graph sample order", outputs[0], model(data,384))
        graph_cases.append([fmt,channels,packet,"shared" if shared else "writable"])
    original = DOMAIN[:6144]
    formats = [("fixed","drop","u8"), ("fixed","drop","s32"), ("float","drop","flt"),
                ("double","drop","dbl"), ("fixed","ignore","s16"), ("fixed","track","s16p"),
                ("fixed","album","s16p")]
    for precision, replay, fmt in formats:
        runs=[output(cli(exe,original,"1.5",channels=2,filters=["aformat=sample_fmts="+fmt],
                         precision=precision,replaygain=replay)) for exe in ff.values()]
        compare_bytes(f"upstream {precision}/{replay}/{fmt}",runs[1],runs[0])
    negatives = negative_control(builds,work,cc,formats)
    big_endian_control(builds,work,cc)
    return {"ffmpeg_commit":REVISION,"q8_gains":GAINS,"all_signed_inputs_per_gain":65536,
            "fractional_or_negative_factors":factors,"reference_checked":bool(lake),"graph_cases":graph_cases,
            "verified_frame_fields":["sample_fmt","ch_layout","sample_rate","nb_samples","pts","duration","metadata","buffer ownership","time_base"],
            "checked_format_cases":formats,"negative_controls":negatives,"simulated_big_endian_planes":True,"odd_bytes_and_invalid_gain_unchanged":True}


def bench(builds, work, out, cc, blocks, cycles, gain):
    if blocks < 2 or blocks % 2 or cycles < 1:
        raise ValueError("use an even positive number of paired blocks and positive cycles")
    if not 0 < gain <= 0x7fffffff or gain == 256:
        raise ValueError("timing requires a positive non-unity Q8 gain")
    bins=api_binaries(builds,work,cc)
    frames=math.lcm(65536,160,4096)
    src=work/"timing.pcm"; src.write_bytes(bench_input("s16le",frames*2))
    cases=list(itertools.product(("s16","s16p"),(160,4096),(0,1)))
    for fmt,n,shared in cases:
        gate=[]
        for mode in bins:
            o=work/(mode+"-gate.pcm"); api(bins[mode],fmt,2,n,shared,gain,0,src,o);gate.append(o.read_bytes())
        compare_bytes(str((fmt,n,shared)),gate[1],gate[0]); assert len(gate[0])==src.stat().st_size
    rng=random.Random(811); pairs={case:[] for case in cases}
    with (out/"timings.tsv").open("w",newline="") as f:
        raw=csv.writer(f,delimiter="\t");raw.writerow(["block","order","format","channels","packet_samples","shared","gain_q8","implementation","ns","frames","scalar_samples"])
        for block in range(blocks):
            order=cases.copy();rng.shuffle(order)
            for case in order:
                fmt,n,shared=case; names=list(bins); pair={}
                if (block+cases.index(case))%2: names.reverse()
                for order_i,mode in enumerate(names):
                    ns,packets,samples=api(bins[mode],fmt,2,n,shared,gain,cycles,src)
                    raw.writerow([block,order_i+1,fmt,2,n,shared,gain,mode,ns,packets,samples]);pair[mode]=ns
                pairs[case].append(pair)
            f.flush()
    with (out/"summary.tsv").open("w",newline="") as f:
        rows=csv.writer(f,delimiter="\t");rows.writerow(["format","channels","packet_samples","shared","stock_Msamples_s","vive_Msamples_s","paired_vive_over_stock_ns","p25","p75"])
        for (fmt,n,shared),vs in pairs.items():
            rates=[statistics.median(frames*2*cycles*1000/v[k] for v in vs) for k in bins]
            q1,mid,q3=statistics.quantiles([v["vive"]/v["stock"] for v in vs],n=4,method="inclusive")
            rows.writerow([fmt,2,n,shared,*[round(x,3) for x in [*rates,mid,q1,q3]]])
    meta={"ffmpeg_revision":REVISION,"platform":platform.platform(),"machine":platform.machine(),
          "compiler":subprocess.check_output([*cc,"--version"],text=True).splitlines()[0],
          "blocks":blocks,"cycles":cycles,"frames_per_cycle":frames,"channels":2,"q8_gain":gain,
          "clock":"monotonic around FFmpeg AVFilter send/receive; each input prepared once before timing; one warm corpus; metadata checked per frame",
          "binary_bytes":{k:{"harness":v.stat().st_size,"ffmpeg":(builds/k/"ffmpeg").stat().st_size} for k,v in bins.items()}}
    (out/"metadata.json").write_text(json.dumps(meta,indent=2)+"\n")
    print((out/"summary.tsv").read_text(),end="")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--builds",type=Path,default=BUILDS)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--volume-source", type=Path, default=PORT / "volume.vive",
                   help="checked producer used to build the candidate")
    p.add_argument("--reference-core", type=Path, default=PORT.parents[1] / "core",
                   help="Lean project corresponding to the candidate compiler")
    p.add_argument("--lake",help="also run the complete signed domains in the checked Lean reference")
    p.add_argument("--bench",action="store_true",help="run the matched in-process filter timing instead of correctness")
    p.add_argument("--blocks",type=int,default=12)
    p.add_argument("--cycles",type=int,default=4)
    p.add_argument("--gain-q8",type=int,default=384,help="fixed gain when timing, in units of 1/256")
    p.add_argument("--fate-builds",type=Path,help="also run FATE on a stock/hybrid pair configured with --fate")
    a=p.parse_args(); a.out.mkdir(parents=True,exist_ok=True); cc=shlex.split(os.environ.get("CC","cc"))
    with tempfile.TemporaryDirectory(prefix="vive-volume-check-") as tmp:
        work=Path(tmp)
        if a.bench:
            bench(a.builds.resolve(),work,a.out.resolve(),cc,a.blocks,a.cycles,a.gain_q8)
        else:
            results=check(a.builds.resolve(), work, cc, a.lake,
                          a.volume_source.resolve(), a.reference_core.resolve())
            if a.fate_builds:
                results["upstream_fate"] = fate_cases(a.fate_builds.resolve())
            (a.out/"correctness.json").write_text(json.dumps(results,indent=2)+"\n")
            print(f"{len(GAINS)} full signed input domains; {len(results['graph_cases'])} matched AVFilter graphs.")
