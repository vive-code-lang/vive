"""Compare stock, the released scalar NAL parser, and checked packed reads."""

import argparse
import ctypes as ct
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from h264_nal_check import Probe, check_host_views, directed_and_fuzz, timing_cases
from h264_nal_build import CACHE, REPO, library
from build import PIN

SCALAR_REVISION = "56999925f08831f07655bcd2d8e1b23dc22f0f37"
PROFILES = ("stock", "scalar", "packed")


def source_at_scalar_revision(directory):
    for relative in ("ports/ffmpeg/h264_nal.vive", "core/std/byte_io.vive"):
        path = directory/relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(subprocess.check_output(["git", "show", f"{SCALAR_REVISION}:{relative}"], cwd=REPO))
    return directory/"ports/ffmpeg/h264_nal.vive"


def compare(probes, cycles):
    orders = list(itertools.permutations(PROFILES))
    results = []
    for case, data in timing_cases():
        source = ct.create_string_buffer(data, len(data)+64)
        for small in (0,1):
            reps = max(4, 500000//len(data))
            expected = None
            # Warm the same input in every implementation before measurements.
            for name in PROFILES:
                total = probes[name].lib.measure(source, len(data), small, reps)
                if expected is not None and total != expected:
                    raise AssertionError(f"warm result mismatch for {case}, {name}")
                expected = total
            rounds = []
            for i in range(len(orders)*cycles):
                order = orders[i%len(orders)]
                ns = {}
                for name in order:
                    start = time.perf_counter_ns()
                    total = probes[name].lib.measure(source, len(data), small, reps)
                    ns[name] = (time.perf_counter_ns()-start)/reps
                    if total != expected:
                        raise AssertionError(f"result mismatch for {case}, {name}, round {i}")
                rounds.append({"order":list(order),"ns":ns})
            ns = {name:statistics.median(r["ns"][name] for r in rounds) for name in PROFILES}
            ratios = {a+"_over_"+b:statistics.median(r["ns"][a]/r["ns"][b] for r in rounds)
                      for a,b in [("packed","scalar"),("packed","stock"),("scalar","stock")]}
            results.append({"case":case,"bytes":len(data),"small_padding":small,"repetitions":reps,
                            "result_sum":expected,"median_ns":ns,"median_paired_ratios":ratios,
                            "rounds":rounds})
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, default=CACHE/"vive-h264-nal-substitution/stock")
    p.add_argument("--vive", type=Path, default=CACHE/"vive-h264-nal-packed/vive")
    p.add_argument("--native-c", type=Path, default=REPO/"core/.lake/build/bin/nativeC")
    p.add_argument("--compiler-revision", help="source revision used to build --native-c, if known")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--cpu-label")
    p.add_argument("--cycles", type=int, default=4, help="each cycle runs all six orders")
    p.add_argument("--report", type=Path, required=True)
    args = p.parse_args()
    if args.cycles < 1:
        p.error("--cycles must be positive")
    stock, vive, native = args.stock.resolve(), args.vive.resolve(), args.native_c.resolve()
    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        probes = {"stock":Probe(tmp,stock,"stock")}
        sources = {"scalar":source_at_scalar_revision(tmp/"frozen"), "packed":HERE/"h264_nal.vive"}
        for profile, source in sources.items():
            link = tmp/profile
            library(link,native,args.cc,source)
            probes[profile] = Probe(tmp,vive,profile,link/"libvive_nal.a")
        checks = {}
        for profile in ("scalar","packed"):
            probe = probes[profile]
            checks[profile] = directed_and_fuzz(probes["stock"],probe)
            check_host_views(probe)
            assert probe.lib.probe_denied_positions()
        results = compare(probes,args.cycles)
        report = {"upstream_revision":PIN,"scalar_source_revision":SCALAR_REVISION,
                  "packed_source":"ports/ffmpeg/h264_nal.vive",
                  "compiler_revision":args.compiler_revision,
                  "system":platform.system(),"release":platform.release(),"architecture":platform.machine(),
                  "cpu":args.cpu_label,
                  "cc":subprocess.check_output([args.cc,"--version"],text=True).splitlines()[0],
                  "flags":"Both Vive archives freshly exported with one nativeC and compiled -std=c11 -O3 -fPIC. The same substituted FFmpeg C probe links each Vive archive. The stock probe compiles its pinned C parser at -O3. Each profile uses identical inputs and padding.",
                  "method":"Nanoseconds per extraction and bit-length call; each packet reuses allocated FFmpeg workspace. All six orders repeat equally. Rows pair equal result sums obtained in the same block. Ratios are medians of per-block ratios, lower is faster. Startup and video decoding are outside the timed interval.",
                  "differential_cases_against_stock":checks,"timings":results}
        args.report.write_text(json.dumps(report,indent=2)+"\n")
        for r in results:
            ratios = r["median_paired_ratios"]
            print(f"{r['case']}, small={r['small_padding']}: packed/scalar={ratios['packed_over_scalar']:.3f}, packed/stock={ratios['packed_over_stock']:.3f}")

