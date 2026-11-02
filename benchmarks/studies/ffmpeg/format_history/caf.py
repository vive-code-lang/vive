# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Exercise the historical CAF public API clocks on their file and memory outputs."""
import importlib.util
import itertools
import json
from pathlib import Path
import statistics
import struct
import subprocess
import urllib.request

HERE = Path(__file__).resolve().parent
MIRROR = "https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/audio/amr_nb/4.75k.wav"


def call(command):
    return subprocess.run(command, capture_output=True, check=True).stdout


def fixtures(stock, source, work, media):
    spec = importlib.util.spec_from_file_location("original_caf_fixture", source / "check.py")
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    chunk, desc = original.chunk, original.desc

    def pcm(rate, count, channels, before=b"", after=b""):
        samples = original.raw16(original.samples(count, channels))
        return (desc(rate, b"lpcm", 2, 2 * channels, 1, channels, 16) + before +
                chunk(b"data", bytes(4) + samples) + after)

    fields = [("k" * 40000, "v" * 46000), ("title", "after a refill"), ("artist", "second")]
    entries = struct.pack(">I", len(fields)) + b"".join(k.encode() + b"\0" + v.encode() + b"\0" for k, v in fields)
    fixed = struct.pack(">QQII", 0, 2307 - 2 - 5, 2, 5)
    quad = struct.pack(">III", (108 << 16) | 4, 0, 0)
    reverse = struct.pack(">III", 0, 0, 2) + b"".join(
        struct.pack(">II", label, 0) + struct.pack("<3f", 0.5, -0.125, 0.75) for label in (2, 1))
    data = {
        "padding-64": pcm(32000, 300, 1, (chunk(b"free", b"") + chunk(b"free", bytes(12))) * 32),
        "pcm-2-5-late-infer": pcm(32000, 2307, 2, after=chunk(b"pakt", fixed)),
        "windows-early": pcm(48000, 567, 2, chunk(b"info", entries)),
        "quad-registry": pcm(48000, 199, 4, chunk(b"chan", quad)),
        "explicit-rl": pcm(48000, 199, 2, chunk(b"chan", reverse)),
    }
    # The original cookie test strips 24 bytes from a CAF writer's 48-byte ALAC cookie.
    # Use its retained 128-packet ALAC period for the same modern wire form.
    alac = (HERE.parent / "fixtures/alac-128.caf").read_bytes()
    pieces = list(original.chunks(alac))
    cookie = next(payload for tag, _, payload in pieces if tag == "kuki")
    if len(cookie) != 48 or cookie[4:12] != b"frmaalac":
        raise ValueError("the retained ALAC input has an unexpected cookie")
    data["alac-modern-128"] = alac[:8] + b"".join(chunk(tag.encode(), payload[24:] if tag == "kuki" else payload)
                                                   for tag, _, payload in pieces)
    paths = {}
    for name, wire in data.items():
        paths[name] = work / (name + ".caf")
        paths[name].write_bytes(wire)
    if media is None:
        media = work / "4.75k.amr"
        with urllib.request.urlopen(MIRROR, timeout=30) as response:
            media.write_bytes(response.read())
    if not media.read_bytes().startswith(b"#!AMR\n"):
        raise ValueError("the FATE source must be amrnb/4.75k.amr")
    paths["amr-0"] = work / "amr-0.caf"
    call([stock / "ffmpeg", "-v", "error", "-y", "-i", media, "-map", "0:a:0", "-map_metadata", "-1",
          "-c:a", "copy", "-fflags", "+bitexact", "-f", "caf", paths["amr-0"]])
    wire = paths["amr-0"].read_bytes()
    parsed = {tag: payload for tag, _, payload in original.chunks(wire)}
    _, codec, _, _, frames, _, _ = struct.unpack(">d4s5I", parsed["desc"])
    if codec != b"samr" or frames != 160 or parsed["data"][4:] != media.read_bytes()[6:]:
        raise ValueError("the CAF AMR descriptor or compressed payload differs from the FATE source")
    return paths


def verify(products, inputs, work):
    results = {}
    for name, path in inputs.items():
        arms = {}
        roles = ("stock", "vive", "copied-row") if name == "windows-early" else ("stock", "vive")
        for arm in roles:
            directory = products / arm
            probe = call([directory / "ffprobe", "-v", "error", "-show_streams", "-show_format", "-show_packets",
                          "-of", "json", path])
            encoded = work / f"{arm}-{name}-remux.caf"
            call([directory / "ffmpeg", "-v", "error", "-y", "-i", path, "-map", "0:a:0", "-map_metadata", "0",
                  "-c:a", "copy", "-fflags", "+bitexact", "-f", "caf", encoded])
            arms[arm] = (probe, encoded.read_bytes())
        if any(value != arms["stock"] for value in arms.values()):
            raise ValueError(f"{name}: registered packet listing or complete CAF remux differs")
        parsed = json.loads(arms["stock"][0])
        if name == "windows-early":
            tags = parsed["format"]["tags"]
            if tags["k" * 31] != "v" * 1023 or tags["title"] != "after a refill" or tags["artist"] != "second":
                raise ValueError("CAF did not truncate and advance to the following metadata fields")
        results[name] = {"input_bytes": path.stat().st_size, "packets": len(parsed["packets"]),
                         "qualified_caf_remux_bytes": len(arms["stock"][1])}
        if name in ("quad-registry", "explicit-rl"):
            movies = []
            for arm in ("stock", "vive"):
                movie = work / f"{arm}-{name}.mov"
                call([products / arm / "ffmpeg", "-v", "error", "-y", "-i", path, "-map", "0:a:0",
                      "-c:a", "copy", "-fflags", "+bitexact", "-f", "mov", movie])
                movies.append(movie.read_bytes())
            if movies[0] != movies[1]:
                raise ValueError(f"{name}: complete MOV atom output differs")
            results[name]["qualified_mov_remux_bytes"] = len(movies[0])
    return results


def timed(products, name, path, mode, iterations, rounds):
    programs = {"stock": products / "stock-api", "vive": products / "vive-api"}
    if (name, mode) == ("windows-early", "metadata"):
        programs["reconstructed_copy"] = products / "copied-row/api"

    def invoke(arm, count):
        return tuple(map(int, call([programs[arm], mode, path, str(count)]).split()))

    totals = {arm: invoke(arm, 1)[2] for arm in programs}
    if len(set(totals.values())) != 1:
        raise ValueError(f"{name}/{mode}: registered client results differ")
    samples = []
    orders = list(itertools.permutations(programs))
    for block in range(rounds):
        order = orders[block % len(orders)]
        pair = {}
        for arm in order:
            wall, cpu, total = invoke(arm, iterations)
            if total != iterations * totals[arm]:
                raise ValueError(f"{name}/{mode}: accumulated result changed")
            pair[arm] = {"inner_wall_ns": wall, "inner_cpu_ns": cpu, "observed_total": total}
        samples.append({"round": block, "order": order, "arms": pair})
    return {"case": name, "operation": mode, "iterations_per_trial": iterations,
            "observed_result_per_call": totals["stock"], "samples": samples,
            "paired_cpu_ratios": {arm: statistics.median(
                s["arms"][arm]["inner_cpu_ns"] / s["arms"]["stock"]["inner_cpu_ns"] for s in samples)
                for arm in programs} if samples else {}}


def replay(products, sources, work, rounds, iterations, media):
    inputs = fixtures(products / "stock", sources / "caf-variants/ports/ffmpeg/caf", work, media)
    qualification = verify(products, inputs, work)
    modes = {
        "padding-64": ("open",), "pcm-2-5-late-infer": ("open",), "alac-modern-128": ("open",),
        "windows-early": ("open", "metadata"), "amr-0": ("metadata",),
        "quad-registry": ("open", "metadata", "mov"), "explicit-rl": ("open", "metadata", "mov"),
    }
    rows = [timed(products, name, inputs[name], mode, iterations, rounds)
            for name, operations in modes.items() for mode in operations]
    return {"qualified": qualification, "registered_api": rows}
