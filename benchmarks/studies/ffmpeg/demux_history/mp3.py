#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the registered MP3 content, tag CRC, seek or packet timing boundary."""
import argparse
import itertools
import json
import os
from pathlib import Path
import platform
import subprocess
import time
import urllib.request

from lame_fixtures import encode_lame

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FATE = "https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/audio/mp3/"
MEDIA = {"gapless.mp3": FATE + "gapless.mp3", "he_44khz.bit": FATE + "he_44khz.wav", "compl.bit": FATE + "compl.wav",
         "l3-test45.bit": "https://raw.githubusercontent.com/lieff/minimp3/ea99364f61c14656440e8d77e9c233ccf3124633/vectors/l3-test45.bit"}
QUIET = "lame-gain-quiet-xing.mp3"
LOUD = "lame-gain-loud-info.mp3"


def fixtures(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for name, url in MEDIA.items():
        if not (folder / name).is_file():
            with urllib.request.urlopen(url) as reply:
                (folder / name).write_bytes(reply.read())
    for name, gain, vbr in [(QUIET, 3, True), (LOUD, 0, False)]:
        if not (folder / name).is_file():
            encode_lame(folder, Path(name).stem, gain, vbr)


def rows(program, *args):
    result = subprocess.check_output([program, *map(str, args)], text=True)
    return [list(map(int, line.split())) for line in result.splitlines()]


def decode(path, codec, forced=True, seek=None, pipe=False):
    fmt = "s16le" if codec == "mp3" else "f32le"
    options = {"toc": ["-usetoc", "1", "-ss", "0.35"], "fast": ["-usetoc", "0", "-fflags", "+fastseek", "-ss", "0.35"]}
    return ["-nostdin", "-v", "error", "-threads", "1", "-c:a", codec, *options.get(seek, []),
            *(["-f", "mp3"] if forced else []), "-i", "pipe:0" if pipe else str(path),
            "-c:a", "pcm_" + fmt, "-f", fmt, "pipe:1"]


def invoke(program, args, env, data=None, capture=True):
    return subprocess.run([program, *args], env={**os.environ, **env}, input=data,
                          stdout=subprocess.PIPE if capture else subprocess.DEVNULL,
                          stderr=subprocess.PIPE, check=True)


def process_case(reference, arms, args, rounds, data=None, trace=None):
    expected = invoke(reference, args, {}, data).stdout
    witnesses = {}
    for name, (program, env) in arms.items():
        observed = invoke(program, args, {**env, "VIVE_MP3_TRACE": "1"}, data)
        if observed.stdout != expected:
            raise ValueError(f"{name} changed the complete output for {args}")
        seen = [line for line in observed.stderr.decode().splitlines() if line.startswith("mp3-history ")]
        if trace:
            trace(name, seen)
        witnesses[name] = seen
    orders = list(itertools.permutations(arms))
    samples = []
    for rnd in range(rounds):
        block = {}
        for name in orders[rnd % len(orders)]:
            program, env = arms[name]
            start = time.perf_counter_ns()
            invoke(program, args, env, data, capture=False)
            block[name] = time.perf_counter_ns() - start
        samples.append(block)
    return {"output_bytes": len(expected), "first_callback_witnesses": witnesses, "wall_ns": samples}


def crc(product, stock, media, rounds):
    callbacks, opens, commands = {}, {}, {}
    for name in ("gapless.mp3", "he_44khz.bit"):
        callbacks[name] = {}
        for kind in ("word", "byte"):
            data = rows(product / ("crc-" + kind), media / name, max(1, rounds))
            callbacks[name][kind] = {"rows": data if rounds else [], "shapes_checked": 256}
    arms = {name: (product / "ffmpeg", {"VIVE_MP3_CRC": name}) for name in ("stock", "prior", "byte", "word")}
    for name in ("gapless.mp3", "he_44khz.bit", QUIET, LOUD):
        path = media / name
        metadata = ["-v", "error", "-f", "mp3", "-i", str(path), "-show_streams", "-show_format", "-of", "json"]
        baseline = invoke(stock / "ffprobe", metadata, {}).stdout
        traces, observations = {}, {}
        for arm, (_, env) in arms.items():
            result = invoke(product / "ffprobe", metadata, {**env, "VIVE_MP3_CRC_CHUNKS": "1"})
            if baseline != result.stdout:
                raise ValueError(f"{name}: {arm} changed the complete metadata")
            traces[arm] = [list(map(int, line.split()[2:])) for line in result.stderr.decode().splitlines()
                           if line.startswith("mp3-history chunk ")]
        if len({json.dumps(v) for v in traces.values()}) != 1:
            raise ValueError(f"{name}: different physical AVIO CRC calls or residues")
        for rnd in range(max(1, rounds)):
            for arm in list(itertools.permutations(arms))[rnd % 24]:
                elapsed, streams, position = map(int, invoke(product / "open", [str(path), "12"], arms[arm][1]).stdout.split())
                if streams != 12:
                    raise ValueError(f"{name}: incomplete MP3 opens")
                observations.setdefault(arm, []).append([elapsed, position])
        if len({v[0][1] for v in observations.values()}) != 1:
            raise ValueError(f"{name}: CRC roles changed the registered open position")
        opens[name] = {"metadata_bytes": len(baseline), "physical_crc_size_seed_residue": traces["word"],
                       "opens_per_arm": 12, "open_ns_and_total_position": observations if rounds else {}}
        for codec in ("mp3", "mp3float"):
            commands[name + "/" + codec] = process_case(stock / "ffmpeg", arms, decode(path, codec), rounds)
    return {"callback_columns": ["bytes", "calls", "round", "stock_ns", "prior_ns", "candidate_ns"],
            "callback": callbacks, "registered_open": opens, "complete_decode": commands}


def seek(product, stock, media, rounds):
    native, commands = {}, {}
    arms = {"stock": (stock / "ffmpeg", {})}
    arms.update({k: (product / ("ffmpeg-seek-" + k), {}) for k in ("tags", "single", "selected")})
    for name in ("gapless.mp3", QUIET, LOUD, "he_44khz.bit"):
        path = media / name
        for mode, kind in enumerate(("open", "toc", "fast", "generic")):
            if mode and name == "he_44khz.bit":
                continue
            data = rows(product / "seek", path, mode, 6, max(1, rounds))
            native[name + "/" + kind] = {"rows": data if rounds else [], "observed_positions": data[0][3]}
    for name in ("gapless.mp3", QUIET):
        for kind, codec in [("linear", "mp3"), ("linear", "mp3float"), ("fast", "mp3"), ("toc", "mp3float")]:
            commands[name + "/" + kind + "/" + codec] = process_case(
                stock / "ffmpeg", arms, decode(media / name, codec, seek=kind), rounds)
    return {"same_executable_arms": ["stock", "prior", "tags", "single", "selected"], "targets_per_block": 6,
            "seek_columns": ["round", "arm", "total_ns", "position_sum"], "open_and_seek": native, "complete_decode": commands}


def packet(product, stock, media, rounds):
    drains, commands = {}, {}
    arms = {"prior": (product / "ffmpeg", {"VIVE_MP3_PACKET_PRIOR": "1"}), "checked": (product / "ffmpeg", {})}
    for name in ("gapless.mp3", "he_44khz.bit", QUIET):
        path = media / name
        data = rows(product / "packet", path, max(1, rounds), 1)
        query = ["-v", "error", "-f", "mp3", "-i", str(path), "-show_packets", "-show_data", "-of", "json"]
        reference = invoke(stock / "ffprobe", query, {}).stdout
        if any(invoke(product / "ffprobe", query, env).stdout != reference for _, env in arms.values()):
            raise ValueError(f"{name}: full ordered MP3 packet metadata or bytes changed")
        packets = json.loads(reference)["packets"]
        drains[name] = {"packets": len(packets), "payload_bytes": sum(int(p["size"]) for p in packets),
                        "qualified_packet_json_bytes": len(reference), "rows": data if rounds else []}
        for codec in ("mp3", "mp3float"):
            commands[name + "/" + codec] = process_case(stock / "ffmpeg", arms, decode(path, codec), rounds)
    return {"drain_modes": ["callback", "public_raw", "public_parsed"],
            "drain_columns": ["mode", "round", "packets", "bytes", "prior_ns", "checked_ns"],
            "drains": drains, "complete_decode": commands}


def content(product, stock, media, rounds):
    raw, commands = {}, {}
    prefixes = {"compl.bit": (2048, 32768, 41495), "l3-test45.bit": (2048, 32768, 200000)}
    queries = []
    for name, sizes in prefixes.items():
        for size in sizes:
            data = rows(product / "probe", media / name, size, 32, max(1, rounds))
            raw[name + "/" + str(size)] = {"score": data[0][0], "calls": 32, "paired_ns": data[1:] if rounds else []}
            queries.extend(f"{media/name}\t{size}\t{hint}\t{mime}" for hint, mime in (("-", "-"), ("clip.mp3", "-"),
                                                                                     ("-", "audio/mpeg")))
    data = ("\n".join(queries) + "\n").encode()
    choices = [invoke(product / ("chooser-" + arm), [], {}, data).stdout for arm in ("stock", "checked")]
    if choices[0] != choices[1]:
        raise ValueError("raw score, public score or chosen format changed")
    arms = {"stock": (product / "ffmpeg", {"VIVE_MP3_PROBE_STOCK": "1"}), "checked": (product / "ffmpeg", {})}
    for name in ("compl.bit", "l3-test45.bit"):
        path = media / name
        for pipe in (False, True):
            for forced in (False, True):
                def check_trace(arm, seen):
                    marker = "mp3-history probe " + arm
                    if (marker in seen) == forced:
                        raise ValueError(f"{name}: unexpected probe dispatch for {arm}, forced={forced}")
                key = "/".join((name, "pipe" if pipe else "file", "forced" if forced else "automatic"))
                commands[key] = process_case(stock / "ffmpeg", arms, decode(path, "mp3", forced, pipe=pipe),
                                              rounds, path.read_bytes() if pipe else None, check_trace)
    return {"raw_callback": raw, "chooser_queries": len(queries), "raw_score_public_score_format": choices[0].decode().splitlines(),
            "complete_decode": commands}


def main():
    common = Path(subprocess.check_output(["git", "-C", ROOT, "rev-parse", "--path-format=absolute", "--git-common-dir"],
                                         text=True).strip()).parent
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("boundary", choices=("crc", "seek", "packet", "content"))
    p.add_argument("--cache", type=Path, default=os.getenv("VIVE_FFMPEG_FORMAT_PRODUCTS", common / ".research-cache/ffmpeg"))
    p.add_argument("--media-dir", type=Path)
    p.add_argument("--rounds", type=int, default=4)
    p.add_argument("--cpu", type=int)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if args.rounds < 0:
        p.error("rounds must be nonnegative")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    cache = args.cache.resolve()
    product, media = cache / "historical/mp3-demux", (args.media_dir or cache / "historical/mp3-media").resolve()
    fixtures(media)
    receipt = json.loads((product / "build.json").read_text())
    stock = Path(receipt["stock_build"])
    receipt["stock_build"] = "$STOCK_BUILD"
    study = {"crc": crc, "seek": seek, "packet": packet, "content": content}[args.boundary]
    observations = study(product, stock, media, args.rounds)
    host = {"cpu": next(x.split(":", 1)[1].strip() for x in Path("/proc/cpuinfo").read_text().splitlines() if x.startswith("model name")),
            "affinity": sorted(os.sched_getaffinity(0)), "kernel": platform.release()}
    report = {"study": "ffmpeg-mp3-demux-" + args.boundary, "host": host, "rounds": args.rounds, "products": receipt,
              "physical_inputs": {name: (media/name).stat().st_size for name in [*MEDIA, QUIET, LOUD]},
              "observations": observations}
    encoded = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
