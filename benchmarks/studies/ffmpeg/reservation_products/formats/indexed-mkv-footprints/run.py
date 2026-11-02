#!/usr/bin/env python3
"""Measure the three full Linux indexed Matroska writer executables."""
import argparse
import csv
import fcntl
import importlib.util
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
FFMPEG = HERE.parents[2]
AV = FFMPEG / "reservation_products/audio/av-recoder-footprints"
sys.path[:0] = [str(AV), str(FFMPEG), str(FFMPEG / "packet_products")]
from model import ROOT, cache_path
from archived import module
from packet_products import indexed
import indexed_build
import prepare as inputs

spec = importlib.util.spec_from_file_location("av_footprint", AV / "run.py")
media_build = importlib.util.module_from_spec(spec)
spec.loader.exec_module(media_build)

ISSUER = "e293808d60be2a2c77e47db545dfdb3cb32e5681"
RESULT = "46e7f1c018e7021d0f1e0019b6db8d8b330768a9"
BENCH = "ports/ffmpeg/mkv_mux/bench"
ACTORS = {"control": "control", "vive": "vive"}


def stage(repo, cache):
    source = cache / "sources"
    app = source / "indexed-mkv"
    app_inputs = json.loads((HERE / "application-roots.json").read_text())
    app_inputs = inputs.application(repo, indexed_build.PRODUCT, set(app_inputs) | {"ports/ffmpeg/build.py"}, app)
    grade = inputs.python_sources(repo, indexed_build.PRODUCT, [
        "ports/ffmpeg/reference.py", "ports/ffmpeg/mkv_mux/check_index.py", "ports/ffmpeg/mkv_mux/check_scope.py",
        "ports/ffmpeg/recode/av/duration.py", "ports/ffmpeg/results/recode/av/bench.py"])
    inputs.extract(repo, indexed_build.PRODUCT, grade, app)
    operators = {f"{BENCH}/{name}.py" for name in ("control", "run", "summarize")}
    inputs.extract(repo, indexed_build.STUDY, operators, app)
    records = {f"{BENCH}/results/{name}" for name in ("summary.json", "environment.json", "rows.tsv", "admission.json")}
    inputs.extract(repo, RESULT, records, app)
    closure = inputs.issuer(repo, ISSUER, source / "issuer")
    media = inputs.stage_media(repo, cache)
    metadata = {"application_revision": indexed_build.PRODUCT, "issuer_revision": ISSUER,
                "writer_operators_revision": indexed_build.STUDY, "results_revision": RESULT,
                "ffmpeg_revision": inputs.UPSTREAM, "media_callbacks_revision": inputs.CALLBACKS,
                "media_issuer_revision": inputs.CALLBACK_CORE, "image2_fix_revision": inputs.IMAGE2,
                "application": app_inputs, "qualification": sorted(grade), "operators": sorted(operators),
                "records": sorted(records), "issuer": closure, "media": media}
    (source / "inputs.json").write_text(json.dumps(metadata, indent=2) + "\n")
    return metadata


def linked(cache, hybrid, issuer, cc):
    products = cache / "products"
    receipt = products / "build-arguments.json"
    requested = {"application": indexed_build.PRODUCT, "issuer": str(issuer), "ffmpeg_build": str(hybrid), "cc": cc}
    roles = {arm: products / name / "vive-ffmpeg" for arm, name in ACTORS.items()}
    matches = receipt.is_file() and json.loads(receipt.read_text()) == requested
    if not matches or not all(path.is_file() for path in roles.values()):
        receipt.unlink(missing_ok=True)
        indexed_build.build(cache / "sources/indexed-mkv", products, hybrid, issuer, cc)
        receipt.write_text(json.dumps(requested, indent=2) + "\n")
    return roles


def measured(source, work, roles):
    original = source / BENCH
    rows = list(csv.DictReader((original / "results/rows.tsv").open(), delimiter="\t"))
    for row in rows:
        for name in ("block", "wall_ns", "user_ns", "system_ns", "exit"):
            row[name] = int(row[name])
    (work / "runs.jsonl").write_text("".join(json.dumps(row) + "\n" for row in rows))
    (work / "metadata.json").write_text(json.dumps({"bins": {k: str(v) for k, v in roles.items()},
                                                   "revision": indexed_build.PRODUCT}) + "\n")
    report = work / "original-reducer.json"
    env = {**os.environ, "PYTHONPATH": str(original) + os.pathsep + str(source / "ports/ffmpeg")}
    subprocess.run([sys.executable, original / "summarize.py", work, "--output", report], check=True, env=env)
    result = json.loads(report.read_text())
    archive = json.loads((original / "results/summary.json").read_text())
    if result["cells"] != archive["cells"]:
        raise ValueError("The historical reducer did not reproduce the six complete-command clock cells")
    return result["sizes"], archive["sizes"]


def qualify(cache, work, roles):
    overrides = {"stock": roles["stock"], "control": roles["control"], "checked": roles["vive"]}
    products = SimpleNamespace(sources=cache / "sources", inputs={"indexed-mkv": HERE / "short-input.mkv"},
                               exe=lambda arm, relative: overrides[arm])
    jobs, _ = indexed(products, work)
    cues = module(products, "indexed-mkv", "mkv_mux/check_index.py")
    outputs = {}
    for job in jobs:
        reference = None
        for arm, command in job.commands.items():
            out = work / f"{job.name}-{arm}.out"
            with out.open("wb") as stdout:
                subprocess.run(command, stdout=stdout, check=True)
            facts, payloads, duration, streams = job.observe(out)
            observed = (facts, payloads, duration, streams)
            if reference is None:
                reference = observed
            elif reference != observed:
                raise ValueError(f"{arm} differs from stock for {job.name}")
            media = out if job.name == "indexed-pipe" else out.with_suffix(".mkv")
            entry = {"container_bytes": media.stat().st_size,
                "packets": len(facts["default"]), "duration_ticks": duration["duration_ticks"],
                "elementary_stream_bytes": {stream: len(data) for stream, data in payloads.items()},
                "decoded_stream_bytes": [len(stream) for stream in streams]}
            if job.name == "indexed-file" and arm == "checked":
                entry["index"] = cues.inspect(roles["stock"].with_name("ffprobe"), media)
            outputs[job.name + "/" + arm] = entry
    return outputs


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=os.environ.get("VIVE_FFMPEG_CACHE"))
    p.add_argument("--archive", type=Path, help="Pinned FFmpeg 8.1.1 source archive")
    p.add_argument("--stock-sdk", type=Path, help="Full original-configuration stock FFmpeg build")
    p.add_argument("--hybrid-sdk", type=Path, help="Full twelve-callback image2-fixed build")
    p.add_argument("--native-c", type=Path, help="Prepared historical e293808d issuer")
    p.add_argument("--products", type=Path, help="Inspect existing control/vive-ffmpeg and vive/vive-ffmpeg")
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--history", action="store_true")
    p.add_argument("--stage-only", action="store_true")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if args.history:
        old = json.loads(inputs.data(args.repo, RESULT, BENCH + "/results/summary.json"))
        result = {"mode": "original linked footprint", "source": RESULT, "issuer": ISSUER,
                  "sizes": old["sizes"], "original_clock_children": old["measured"] + old["warmups"]}
    else:
        if not args.stage_only and (platform.system(), platform.machine()) != ("Linux", "x86_64"):
            p.error("Running the original products requires x86-64 Linux")
        base = cache_path(args.cache)
        cache = base / "historical/reservation-products/indexed-mkv-full-footprints"
        cache.mkdir(parents=True, exist_ok=True)
        with (cache / "build.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            marker = cache / "sources/inputs.json"
            if not marker.is_file() or args.stage_only:
                stage(args.repo, cache)
            if args.stage_only:
                result = json.loads(marker.read_text())
            else:
                need_hybrid = not args.hybrid_sdk and not args.products
                need_stock = not args.stock_sdk
                archive = args.archive
                if (need_stock or need_hybrid) and not archive:
                    archive = media_build.fetch(base / "n8.1.1.tar.gz",
                        f"https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/{inputs.UPSTREAM}")
                stock = (media_build.media(cache, archive, "stock", None, args.cc, args.jobs) if need_stock
                         else args.stock_sdk.resolve())
                hybrid = args.hybrid_sdk.resolve() if args.hybrid_sdk else None
                if need_hybrid:
                    callback_issuer = media_build.build_issuer(cache, "callback-issuer")
                    hybrid = media_build.media(cache, archive, "vive", callback_issuer, args.cc, args.jobs)
                sdk = {"stock": media_build.configuration(stock)}
                if hybrid:
                    sdk["hybrid"] = media_build.configuration(hybrid)
                expected = json.loads((cache / "sources/historical-config.json").read_text())["ffmpeg_config"]
                for arm, config in sdk.items():
                    if media_build.options(config["FFMPEG_CONFIGURATION"]) != media_build.options(expected[arm]["FFMPEG_CONFIGURATION"]):
                        raise ValueError(f"{arm} SDK does not have the recorded full configuration")
                roles = (linked(cache, hybrid, args.native_c or media_build.build_issuer(cache, "issuer"), args.cc)
                         if not args.products else {k: args.products.resolve() / v / "vive-ffmpeg" for k, v in ACTORS.items()})
                roles = {"stock": stock / "ffmpeg", **roles}
                work = Path(tempfile.mkdtemp(prefix="qualification-", dir=cache))
                sizes, archived = measured(cache / "sources/indexed-mkv", work, roles)
                outputs = qualify(cache, work, roles)
                result = {"mode": "supplied application images" if args.products else "source-built application images",
                          "source": indexed_build.PRODUCT, "issuer": ISSUER, "runtime": indexed_build.PRODUCT,
                          "ffmpeg": inputs.UPSTREAM, "configurations": sdk, "sizes": sizes, "archived_sizes": archived,
                          "cc": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                          "complete_outputs": outputs, "work": str(work)}
    encoded = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(encoded)
    else:
        sys.stdout.write(encoded)


if __name__ == "__main__":
    main()
