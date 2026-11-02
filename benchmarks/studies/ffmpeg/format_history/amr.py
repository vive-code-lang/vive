# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the public format and parser callback timers recovered from the original AMR studies."""
import importlib.util
import itertools
import json
from pathlib import Path
import statistics
import subprocess

HERE = Path(__file__).resolve().parent
ORACLES = json.loads((HERE / "original/amr-observations.json").read_text())


def media_module(source):
    spec = importlib.util.spec_from_file_location("registered_amr_media", source)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def timed(label, arms, args, expected, units, rounds):
    def invoke(exe):
        fields = list(map(int, subprocess.check_output([exe, *map(str, args)]).split()))
        if fields[:-1] != expected:
            raise ValueError(f"{label}: historical callback observations differ: {fields[:-1]}")
        return fields[-1]

    for exe in arms.values():
        invoke(exe)
    orders = list(itertools.permutations(arms))
    samples = []
    for block in range(rounds):
        order = orders[block % len(orders)]
        samples.append({"round": block, "order": order, "elapsed_ns": {arm: invoke(arms[arm]) for arm in order}})
    summary = {}
    if samples:
        for arm in arms:
            values = [row["elapsed_ns"][arm] for row in samples]
            summary[arm] = {"ns_per_unit": statistics.median(values) / units,
                            "paired_ratio": statistics.median(v / r["elapsed_ns"]["stock"] for v, r in zip(values, samples))}
    return {"case": label, "units": units, "qualified_observations": expected,
            "samples": samples, "summary": summary}


def probes(products, work, iterations, rounds):
    timers = {"stock": products / "amr-format/stock/timer",
              "first": products / "amr-format-first/external/timer",
              "external": products / "amr-format/external/timer", "embedded": products / "amr-format/embedded/timer"}
    cases = [("container-match", "amr", work / "nb.amr", iterations * 512),
             ("container-other", "amr", work / "nb-raw.forced", iterations * 512),
             ("raw-narrow", "amrnb", work / "nb-raw.forced", iterations * 8),
             ("raw-wide", "amrwb", work / "wb-raw.forced", iterations * 8)]
    for band, toc, size in (("nb", 60, 32), ("wb", 68, 61)):
        path = work / (band + "-repeated-toc.raw")
        path.write_bytes(bytes([toc]) * size * 116)
        cases.append(("flat-" + band, "amr" + band, path, iterations * 2))
    output = []
    for label, fmt, path, count in cases:
        score = ORACLES["probe_score"][label]
        for arm in ("first", "external", "embedded"):
            pair = {"stock": timers["stock"], arm: timers[arm]}
            row = timed(label, pair, ["probe", fmt, path, count], [score, score * count, count], count, rounds)
            row.update(checked=arm, unit="registered read_probe call")
            output.append(row)
    return output


def parser(products, sources, work, iterations, rounds):
    author = media_module(sources / "amr-parser/ports/ffmpeg/amr_parser/check.py")
    source = products / "amr-parser"
    qualified, rows = [], []
    for wide, band in enumerate(("nb", "wb")):
        payload = author.stream(wide)
        path = work / (band + "-all-modes.raw")
        path.write_bytes(payload)
        for channels, chunk in ((1, 1024), (1, 13), (2, 61), (1, 1)):
            label = f"{band}-{channels}ch-{chunk}B"
            expect = ORACLES["parser_stream"][label]
            cli_args = [band, str(channels), str(chunk), "0", path]
            stock = subprocess.check_output([source / "stock/stock/amr-parser-client", *cli_args])
            emitted = [bytes.fromhex(line.decode().split()[10]) for line in stock.splitlines()
                       if int(line.split()[3]) != 0]
            if b"".join(emitted) != payload or len(emitted) != expect[1]:
                raise ValueError(f"{label}: stock parser changed the original 64-frame source")
            for form, directory in (("first", products / "amr-parser-first"), ("state", source)):
                arms = {"stock": source / "stock/timer"}
                for arm in ("external", "embedded"):
                    if subprocess.check_output([directory / arm / "vive/amr-parser-client", *cli_args]) != stock:
                        raise ValueError(f"{label}/{form}/{arm}: complete registered parser output differs")
                    arms[arm] = directory / arm / "timer"
                row = timed(label, arms, [band, channels, chunk, iterations, path],
                            [x * iterations for x in expect], iterations, rounds)
                row.update(form=form, unit="complete parser stream")
                rows.append(row)
            qualified.append({"case": label, "input_bytes": len(payload), "emitted_bytes": sum(map(len, emitted)),
                              "emitted_packets": len(emitted), "qualified_trace_bytes": len(stock)})
    return {"qualified": qualified, "parser_streams": rows}
