#!/usr/bin/env python3
"""Replay the three registered WavPack DSD decoders and original resident AVCodec client."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile
from types import SimpleNamespace

from run import inspect


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_AUDIO_PRODUCTS"))
    parser.add_argument("--sources", type=Path, help="override the staged original timing source")
    parser.add_argument("--original", action="store_true", help="include 16 MiB copy/fast/high and the upstream DSD stream")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--samples", type=int, default=3, help="accepted balanced groups per input/method")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if not args.cache or args.samples < 1: parser.error("a prepared cache and a positive sample count are required")
    cache = args.cache.resolve()
    root = cache / "dsd"
    src = args.sources.resolve() if args.sources else cache / "sources/dsd-receiver"
    mod = src / "ports/ffmpeg/wavpack/decoder/bench.py"
    spec = importlib.util.spec_from_file_location("original_dsd_bench", mod)
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    arms = {arm: root/"products"/arm for arm in ("stock", "envelope", "dsd")}
    products = {arm: inspect(path/"ffmpeg", arm, "--enable-libvive-wavpack-decode") for arm, path in arms.items()}
    cases = json.loads((root/"media/inputs.json").read_text())
    if not args.original: cases = [c for c in cases if c['dsd_bytes'] == 65536 and not c['original']]
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory(prefix="vive-wavpack-dsd-") as temp:
        work = Path(temp)
        if args.check_only:
            clients = {arm: original.resident(ff, work/arm) for arm, ff in arms.items()}
            rows = []
            for case in cases:
                output = original.verify(case, arms)
                rounds = 32 if case['dsd_bytes'] == 65536 else 1
                counts = {arm: subprocess.check_output([client,case['file'],str(rounds)], text=True).strip()
                          for arm, client in clients.items()}
                if len(set(counts.values())) != 1 or int(counts['stock'].split()[1])*2 != case['dsd_bytes']:
                    raise ValueError(f"resident decoded sample counts differ for {case['file']}")
                rows.append({"case":case, "full_float_bytes":output, "resident_rounds":rounds, "resident_output":counts})
            result = {"cpu":cpu, "cells":rows, "rounds":0}
        else:
            inputs = work/"inputs.json"
            inputs.write_text(json.dumps(cases))
            result = original.timing(SimpleNamespace(cpu=cpu, groups=args.samples, inputs=inputs, work=work,
                                                     raw=work/"raw.json.gz", **arms))
    result.update(study="ffmpeg-wavpack-dsd", host=platform.platform(), original_geometry=args.original, products=products)
    text = json.dumps(result, indent=2)+"\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else: print(text, end="")


if __name__ == "__main__": main()
