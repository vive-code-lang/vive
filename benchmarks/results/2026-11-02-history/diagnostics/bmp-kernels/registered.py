#!/usr/bin/env python3
"""Relink two BMP exports in an otherwise fixed registered FFmpeg SDK and run the existing clock."""
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
from statistics import median
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT / "benchmarks/studies/ffmpeg"))
from model import cache_path
from reservation_products import studies
from reservation_products.issued_sdk import link_client
from reservation_products.sdk import link_tool

controls = runpy.run_path(str(HERE / "replay.py"))
KERNELS = {"palette":"video_bmp_palette", "rows":"video_bmp_rows"}
ARMS = ("before", "after", "word", "copy", "both")
COHORTS = (("historical", "before", "after"), ("after", "word", "both"), ("after", "copy", "both"))


def providers(args, study, native):
    old = study.output(args.cache) / "providers/padded-external"
    original = old / "libvive_bmp.a"
    members = subprocess.check_output(["ar", "t", original], text=True).splitlines()
    new_members = {"vive_bmp_encode_" + name + ".o" for name in KERNELS}
    assert new_members <= set(members)
    products = {}
    for arm in ARMS:
        dest = args.output / "providers" / arm
        dest.mkdir(parents=True, exist_ok=True)
        archive = dest / original.name
        shutil.copyfile(original, archive)
        profile = "before" if arm == "before" else "after"
        objects = []
        for name, kernel in KERNELS.items():
            inputs = Path(native["products"][kernel]["inputs"])
            source = (inputs / (profile + ".c")).read_text()
            if name == "palette" and arm in ("word", "both"):
                source = controls["packed_words"](source, True, True)
            if name == "rows" and arm in ("copy", "both"):
                source = controls["placement"].restore_copy((inputs / "before.c").read_text(), source)
            symbol = "vive_bmp_encode_" + name
            unit = dest / (symbol + ".c")
            unit.write_text(source)
            obj = unit.with_suffix(".o")
            includes = Path(native["prepared"]) / "runtime" / profile
            subprocess.run([args.cc, "-std=c11", "-O3", "-fPIC", "-I", includes,
                            "-include", old / "bmp_vive.h", "-Dvive_bench_" + kernel + "=" + symbol,
                            "-c", unit, "-o", obj], check=True)
            objects.append(obj)
        subprocess.run(["ar", "r", archive, *objects], check=True)
        assert subprocess.check_output(["ar", "t", archive], text=True).splitlines() == members
        for member in set(members) - new_members:
            assert subprocess.check_output(["ar", "p", archive, member]) == subprocess.check_output(["ar", "p", original, member])
        products[arm] = archive
    return products, members


def relink(args, study, origin, archives):
    historical = study.output(args.cache) / origin / "padded-external"
    sdk = args.cache / "historical/reservation-products/image-codec-sdk" / origin
    source, build = sdk / "source", sdk / "build"
    components = sorted((historical / "components").rglob("*.o"))
    outputs = {"historical": historical}
    for arm, archive in archives.items():
        dest = args.output / origin / arm
        dest.mkdir(parents=True, exist_ok=True)
        link_tool(build, "ffmpeg", dest / "ffmpeg", components, [archive], dest / "build.log", symbols=True)
        link_client(build, source, study.directory / "resident.c", dest / "resident", args.cc,
                    [*components, archive], flags=("-O3",))
        outputs[arm] = dest
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", type=Path, required=True, help="Linux four-arm BMP bench check directory")
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_FFMPEG_CACHE"))
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--windows", type=int, default=1)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--full", action="store_true", help="both FFmpeg origins and all three measured encoder inputs")
    args = parser.parse_args()
    args.cache, args.output = cache_path(args.cache), args.output.resolve()
    native = json.loads((args.built / "build.json").read_text())
    study = studies()["bmp"]
    origins = ("git", "official") if args.full else ("git",)
    inputs = ("rle4", "rle8", "small") if args.full else ("rle4",)
    archives, members = providers(args, study, native)
    products = {origin: relink(args, study, origin, archives) for origin in origins}
    raw, ratios = [], []
    for window in range(args.windows):
        for arms in COHORTS:
            aliases = dict(zip(("baseline", "mapped", "padded"), arms))
            aliases["stock"] = "stock"
            artifacts = args.output / ("window-" + str(window)) / ("-".join(arms))
            cmd = [ROOT / "benchmarks/bench", "study", "ffmpeg-port-bmp", "--",
                   "--cache", args.cache, "--rounds", str(args.rounds), "--artifacts", artifacts]
            if args.cpu is not None:
                cmd.extend(["--cpu", str(args.cpu)])
            for origin in origins:
                for scene in inputs:
                    cmd.extend(["--job", f"{origin}-r24-{scene}-encode-resident"])
                for slot, arm in aliases.items():
                    if arm == "stock":
                        continue
                    for kind in ("ffmpeg", "resident"):
                        cmd.extend(["--arm", f"{origin}-{slot}-{kind}={products[origin][arm] / kind}"])
            subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL)
            report = json.loads((artifacts / "report.json").read_text())
            for job in report["jobs"]:
                blocks = {}
                for sample in job["samples"]:
                    arm = aliases[sample["arm"]]
                    blocks.setdefault(sample["round"], {})[arm] = sample["operation_ns"]
                    raw.append({"window":window, "cohort":list(arms), "job":job["name"], "arm":arm,
                                "round":sample["round"], "units":job["units"], "operation_ns":sample["operation_ns"],
                                "wall_ns":sample["wall_ns"], "child_cpu_ns":sample["child_cpu_ns"],
                                "qualified_packet_bytes":job["qualification_bytes"][sample["arm"]]})
                ratios.append({"window":window, "cohort":list(arms), "job":job["name"],
                               "ns_per_frame":{a:median(b[a] / job["units"] for b in blocks.values()) for a in aliases.values()},
                               "paired_over_stock":{a:median(b[a]/b["stock"] for b in blocks.values()) for a in arms},
                               "paired_over_first":{a:median(b[a]/b[arms[0]] for b in blocks.values()) for a in arms}})
    receipt = {"compiler_roles":native["manifest"]["compilers"], "original_provider_members":members,
               "replaced_members":["vive_bmp_encode_palette.o", "vive_bmp_encode_rows.o"],
               "compiler_flags":["-std=c11","-O3","-fPIC"], "cpu":args.cpu, "rounds":args.rounds,
               "windows":args.windows, "source_origins":list(origins), "samples":raw, "paired":ratios}
    (args.output / "registered.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"{len(raw)} registered encoder samples and {len(ratios)} paired job/cohort records")


if __name__ == "__main__":
    main()
