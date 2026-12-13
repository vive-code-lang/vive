"""Measure edit-to-linked-library latency separately from steady-state native reads."""
import argparse
from pathlib import Path
import json
import os
import platform
import shutil
from statistics import median
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.process_memory import RssLauncher

FIXTURE = ROOT / "core/tests/integration/packages"
READERS = {name+"_read": "vive_"+name+"_read" for name in ("guarded", "direct")}
READER_SOURCES = [FIXTURE/name for name in ("wire/lib.vive", "direct/client.vive", "guarded/client.vive")]


def whole_library(cc, work, sources=READER_SOURCES, exports=READERS):
    source = sources[0]
    if len(sources) > 1:
        source = work/"together.vive"
        source.write_text("\n".join(path.read_text() for path in sources))
    units = []
    for procedure, symbol in exports.items():
        unit = work/(symbol+".c")
        with unit.open("w") as out:
            subprocess.run([ROOT/"core/.lake/build/bin/nativeC", "export", source, procedure, symbol],
                           stdout=out, check=True)
        units.append(unit)
    library = work/"monolithic.so"
    subprocess.run([cc, "-O3", "-std=c11", "-fPIC", "-shared", "-I", ROOT/"core/runtime",
                    *units, "-o", library], check=True)
    return library


def reader_edits(wire, build):
    wire.write_text(wire.read_text().replace("add output a 1","add output a 2"))
    build("private")
    wire.write_text(wire.read_text().replace("u32le","u32be"))
    build("imported-body")
    wire.write_text(wire.read_text().replace("set consumed 4","set consumed 8"))
    build("generic")
    wire.write_text(wire.read_text().replace("index:word","val index:word",1))
    build("public")
    wire.write_text((FIXTURE/"wire/lib.vive").read_text())
    build("restore")
    checked_source = wire.read_text()
    wire.write_text(checked_source.replace("bytes.read loaded data offset u32le ?", "le offset 7 ?\n  set loaded 0"))
    build("effects")
    wire.write_text(checked_source)
    build("restore-effects")


MOTION = ROOT/"ports/ffmpeg"


def motion_project(src):
    for name in ("me_cmp/pixels.vive", "hpel/rows.vive"):
        (src/name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(MOTION/name, src/name)
    (src/"vive.toml").write_text('[package]\nlanguage="1"\nname="motion"\nversion="1"\n'
                                 'sources=["me_cmp/pixels.vive"]\n[exports]\nme_sad="vive_me_sad"\n')
    return src


def run():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--motion", action="store_true", help="time the FFmpeg motion score and an edit to its shared predictor")
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--calls", type=int, default=4000000)
    opts = p.parse_args()
    cc = os.getenv("CC", "clang")
    records, runtime, sizes = [], [], {}
    with tempfile.TemporaryDirectory(prefix="vive-package-clock-") as temp:
        work = Path(temp)
        rss = RssLauncher(work, cc)
        harness = work/"time-read"
        host = [cc, "-O3", Path(__file__).with_name("package_calls.c"), "-o", harness]
        subprocess.run(host + ([] if sys.platform == "darwin" else ["-ldl"]), check=True)
        if opts.motion:
            clients = {"sad": "vive_me_sad"}
            mono = whole_library(cc, work, [MOTION/"me_cmp/pixels.vive"], {"me_sad": "vive_me_sad"})
        else:
            clients = {n: "vive_"+n+"_read" for n in ("direct", "guarded")}
            mono = whole_library(cc, work)
        for trial in range(opts.rounds):
            src = work/f"src-{trial}"
            if opts.motion:
                project = motion_project(src)
            else:
                shutil.copytree(FIXTURE,src)
                project = src/"application"
            cache = work/f"cache-{trial}"
            def build(label, *extra):
                out = work/f"{trial}-{label}.so"
                command = [ROOT/"vive","package","build",project,"--cache",cache,"-o",out,*extra]
                start = time.perf_counter_ns()
                row = json.loads(subprocess.check_output(rss.command(command)))
                wall = (time.perf_counter_ns()-start)/1e6
                records.append(dict(trial=trial, stage=label, wall_ms=wall, driver_ms=row["seconds"]*1000, peak_rss_bytes=rss.peak_bytes(),
                                    admitted=row["checked"], optimized=row["optimized"], objects=row["objects"],
                                    refreshed=row["refreshed_packages"], link=row["linked"], plan=row["plan_rebuilt"]))
                return out
            plain=build("cold")
            build("noop")
            if opts.motion:
                helper = project/"hpel/rows.vive"
                text = helper.read_text()
                helper.write_text(text.replace("lane.avg_up(a,b,8)", "lane.avg_up(b,a,8)"))
                build("imported-body")
                helper.write_text(text)
                build("restore")
            else:
                reader_edits(src/"wire/lib.vive", build)
            thin=build("thin", "--thinlto")
            arms = [("monolithic",mono),("separate",plain),("thin",thin)]
            arms = arms[trial % len(arms):]+arms[:trial % len(arms)]
            for name,lib in arms:
                sizes[name] = lib.stat().st_size
                for client, symbol in clients.items():
                    ns = float(subprocess.check_output([harness,lib,symbol,str(opts.calls)]))
                    runtime.append(dict(trial=trial,arm=name,client=client,ns_per_call=ns))
    revision = ((ROOT/"revision").read_text().strip() if (ROOT/"revision").is_file() else
                subprocess.check_output(["git","-C",ROOT,"rev-parse","HEAD"],text=True).strip())
    result = dict(source_revision=revision,platform=platform.platform(),compiler=subprocess.check_output([cc,"--version"],text=True).splitlines()[0],
                  calls=opts.calls, build=records, runtime=runtime, library_bytes=sizes)
    opts.output.parent.mkdir(parents=True, exist_ok=True)
    opts.output.write_text(json.dumps(result,indent=2)+"\n")
    for stage in dict.fromkeys(r["stage"] for r in records):
        rows=[r for r in records if r["stage"] == stage]
        print(stage,round(median(r["wall_ms"] for r in rows),1),round(median(r["peak_rss_bytes"] for r in rows)/2**20,1),
              len(rows[0]["admitted"]),len(rows[0]["optimized"]),len(rows[0]["objects"]))
    for client in clients:
        print(client, {arm:round(median(r["ns_per_call"] for r in runtime if r["arm"]==arm and r["client"]==client),2)
                       for arm in sizes})
    print(sizes)


if __name__ == "__main__":
    run()
