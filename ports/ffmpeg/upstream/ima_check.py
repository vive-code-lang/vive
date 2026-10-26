"""Exercise FFmpeg's registered 4-bit IMA WAV path against its unmodified decoder."""
import argparse
import json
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

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from ima_build import OUT
from qoi_upstream_check import link_line

PIN = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
GENERATED_FATE = (
    "fate-acodec-adpcm-ima_wav", "fate-acodec-adpcm-ima_wav-trellis",
    "fate-seek-acodec-adpcm-ima_wav", "fate-seek-acodec-adpcm-ima_wav-trellis",
)
SAMPLE_FATE = "fate-adpcm-ima_wav-stereo"
SAMPLE_PATH = Path("qt-surge-suite/surge-2-16-L-ms11.mov")
CASES = ((1, 32), (2, 32), (1, 1024), (2, 1024))


def run(*cmd, **kw):
    return subprocess.run(cmd, check=True, **kw)


def output(*cmd, **kw):
    return subprocess.check_output(cmd, **kw)


def decode(exe, source, env=None):
    return subprocess.run([exe, "-nostdin", "-hide_banner", "-loglevel", "error", "-xerror",
                           "-c:a", "adpcm_ima_wav", "-i", source, "-c:a", "pcm_s16le",
                           "-f", "s16le", "pipe:1"], env=env, capture_output=True)


def successful(result):
    if result.returncode:
        raise RuntimeError(result.stderr.decode(errors="replace"))
    return result.stdout


def chunk(wav, name):
    p = 12
    while p + 8 <= len(wav):
        size, = struct.unpack_from("<I", wav, p + 4)
        if wav[p:p+4] == name:
            return p + 8, size
        p += 8 + size + (size & 1)
    raise ValueError(f"missing {name!r} in stock fixture")


def write_encoded(stock, temp, channels, align):
    per_block = 1 + 8 * (align // (4 * channels) - 1)
    frames = 17 * per_block
    pcm = b"".join(struct.pack("<h", ((i * 40503 + ch * 23321) & 65535) - 32768)
                   for i in range(frames) for ch in range(channels))
    source = temp / f"encoded-{channels}-{align}.wav"
    run(stock, "-nostdin", "-v", "error", "-f", "s16le", "-ar", "16000", "-ac", str(channels),
        "-i", "pipe:0", "-c:a", "adpcm_ima_wav", "-block_size", str(align), source, input=pcm)
    wav = source.read_bytes()
    pos, size = chunk(wav, b"data")
    raw = temp / f"blocks-{channels}-{align}"
    raw.write_bytes(wav[pos:pos+size])
    assert size == 17 * align
    return source, raw, per_block


def handcrafted(bits, channels, blocks=4):
    # Values follow n8.1.1's documented IMA WAV packing for one group per channel.
    group, count = {2: (4, 16), 3: (12, 32), 4: (4, 8), 5: (20, 32)}[bits]
    align, samples = channels * (4 + group), 1 + count
    fmt = struct.pack("<HHIIHHHH", 17, channels, 16000, 16000 * align // samples,
                      align, bits, 2, samples)
    packed = bytearray()
    for block in range(blocks):
        for c in range(channels):
            packed += struct.pack("<hBB", (c * 18213 + block * 989) - 1000, (13 * c + block) % 89, 0)
        packed.extend((31 * i + block * 83) & 255 for i in range(group * channels))
    def field(name, data):
        return name + struct.pack("<I", len(data)) + data + b"\0" * (len(data) & 1)
    body = b"WAVE" + field(b"fmt ", fmt) + field(b"fact", struct.pack("<I", blocks * samples)) + field(b"data", packed)
    return b"RIFF" + struct.pack("<I", len(body)) + body, blocks * samples * channels * 2


def api_binary(root, mode, temp, cc):
    build = root / mode
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    exe = temp / f"api-{mode}"
    cmd = [cc, "-std=c11", "-O3", "-I" + str(build), "-I" + str(root / ("src-" + mode)),
           HERE / "ima_api.c", build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
           "-L" + str(root / "link")]
    for lib in ("avcodec", "avutil"):
        cmd.extend(shlex.split(config["EXTRALIBS-" + lib]))
    run(*cmd, "-o", exe)
    return exe


def prove_registration(root):
    marks = {}
    for mode in ("stock", "vive"):
        build = root / mode
        obj = output("nm", "-u", build / "libavcodec/adpcm.o", text=True)
        seen = sorted({line.split()[-1].lstrip("_") for line in obj.splitlines()
                       if line.split() and line.split()[-1].lstrip("_").startswith("vive_")})
        assert seen == (["vive_decode_ima_wav_plane"] if mode == "vive" else [])
        marks[mode] = seen
    return marks


def negative_binary(root, temp):
    args = link_line(root / "vive")
    obj, exe = temp / "refusal.o", temp / "ffmpeg-refusal"
    run(args[0], "-std=c11", "-O2", "-I", HERE, "-c", HERE / "ima_refusal.c", "-o", obj)
    args[args.index("ffmpeg_g")] = str(exe)
    args[args.index("-lvive_ima")] = str(obj)
    run(*args, cwd=root / "vive")
    return exe


def check_edges(root, temp, cases, probe):
    controls = []
    for channels in (1, 2):
        source = cases[channels, 32][0]
        for selected in range(channels):
            for mode in ("refuse", "short"):
                env = dict(os.environ, VIVE_IMA_PROBE_MODE=mode, VIVE_IMA_PROBE_CHANNEL=str(selected))
                rejected = decode(probe, source, env)
                marker = f"Vive IMA plane {selected}/{channels} {mode}".encode()
                assert rejected.returncode and not rejected.stdout and marker in rejected.stderr, rejected
                controls.append([channels, selected, mode])
        wav = bytearray(source.read_bytes())
        offset, _ = chunk(wav, b"data")
        wav[offset + 4 * (channels - 1) + 2] = 89
        invalid = temp / f"invalid-{channels}.wav"
        invalid.write_bytes(wav)
        for mode in ("stock", "vive"):
            p = decode(root / mode / "ffmpeg", invalid)
            assert p.returncode and not p.stdout, (mode, channels)
    unchanged = []
    for bits in (2, 3, 5):
        for channels in (1, 2):
            wav, expected = handcrafted(bits, channels)
            sample = temp / f"{bits}bit-{channels}.wav"
            sample.write_bytes(wav)
            reference = successful(decode(root / "stock/ffmpeg", sample))
            actual = successful(decode(root / "vive/ffmpeg", sample))
            result = decode(probe, sample, dict(os.environ, VIVE_IMA_PROBE_MODE="refuse", VIVE_IMA_PROBE_CHANNEL="0"))
            assert len(reference) == expected and successful(result) == actual == reference, (bits, channels)
            assert b"Vive IMA plane" not in result.stderr
            unchanged.append([bits, channels, expected])
    return {"failed_native_controls": controls, "invalid_step_index_refusals": ["mono", "stereo"],
            "stock_only_depths": unchanged}


def packet_tails(root, temp):
    cases = []
    for channels in (1, 2):
        wav, _ = handcrafted(4, channels, blocks=1)
        start, _ = chunk(wav, b"data")
        fmt, _ = chunk(wav, b"fmt ")
        fact, _ = chunk(wav, b"fact")
        for size, frames, fails in ((4*channels, 1, False), (8*channels, 9, False), (8*channels + 1, 9, True)):
            # Declare a larger block, so get_nb_samples must use the available
            # complete groups and the host can see any unconsumed trailing byte.
            buf = bytearray(wav[:start] + (wav[start:] + b"\0")[:size])
            struct.pack_into("<H", buf, fmt + 12, 32)
            struct.pack_into("<H", buf, fmt + 18, 1 + (32 // (4*channels) - 1) * 8)
            struct.pack_into("<I", buf, fact, frames)
            struct.pack_into("<I", buf, start - 4, size)
            if size & 1:
                buf += b"\0"
            struct.pack_into("<I", buf, 4, len(buf) - 8)
            source = temp / f"tail-{channels}-{size}.wav"
            source.write_bytes(buf)
            stock, vive = [decode(root / mode / "ffmpeg", source) for mode in ("stock", "vive")]
            assert bool(stock.returncode) == fails and stock.returncode == vive.returncode
            assert len(stock.stdout) == frames * 2 * channels and stock.stdout == vive.stdout
            cases.append(dict(channels=channels, packet_bytes=size, frames=frames, error=fails))
    return cases


def fate(root, samples):
    targets = list(GENERATED_FATE)
    if samples:
        assert (samples / SAMPLE_PATH).is_file(), f"Missing upstream FATE sample {samples / SAMPLE_PATH}"
        targets.append(SAMPLE_FATE)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(root))
    for mode in ("stock", "vive"):
        build = root / mode
        args = ["make"] + ([f"SAMPLES={samples}"] if samples else [])
        available = set(output(*args, "-s", "fate-list", cwd=build, env=env, text=True).splitlines())
        assert not (set(targets) - available), (mode, set(targets)-available)
        run(*args, "-j5", *targets, cwd=build, env=env)
    fixture_bytes = {}
    for flavour in ("adpcm-ima_wav", "adpcm-ima_wav-trellis"):
        file = Path("tests/data/fate") / f"acodec-{flavour}.wav"
        ref = (root / "stock" / file).read_bytes()
        assert (root / "vive" / file).read_bytes() == ref
        fixture_bytes[file.name] = len(ref)
    return {"executions_per_build": targets, "byte_identical_encoded_fixtures": fixture_bytes}


def profile(api, cases, blocks, cycles):
    rng = random.Random(20261026)
    samples = []
    for block in range(blocks):
        keys = list(cases)
        rng.shuffle(keys)
        for channels, align in keys:
            pair = ["stock", "vive"]
            if (block + CASES.index((channels, align))) % 2:
                pair.reverse()
            results = []
            raw = cases[channels,align][1]
            for mode in pair:
                ns, packets, frames, digest = map(int, output(api[mode], raw, str(align), str(channels),
                                                             str(cycles), "-", text=True).split())
                results.append((packets, frames, digest))
                samples.append(dict(block=block, mode=mode, position=pair.index(mode), channels=channels,
                                    block_bytes=align, ns=ns, packets=packets, samples_per_channel=frames, digest=digest))
            assert results[0] == results[1]
    ratios = []
    for channels, align in cases:
        pairs = {b:{r["mode"]:r["ns"] for r in samples if r["block"]==b and r["channels"]==channels
                    and r["block_bytes"]==align} for b in range(blocks)}
        measured = [p["vive"]/p["stock"] for p in pairs.values()]
        lo, _, hi = statistics.quantiles(measured, method="inclusive")
        ratios.append(dict(channels=channels, block_bytes=align, median_vive_over_stock=statistics.median(measured),
                           q25=lo, q75=hi))
    return {"clock":"CLOCK_MONOTONIC", "cycles":cycles, "blocks":blocks, "seed":20261026,
            "ratios":ratios, "samples":samples}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--samples", type=Path, help="FATE directory containing qt-surge-suite/surge-2-16-L-ms11.mov")
    p.add_argument("--report", type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--profile", action="store_true")
    p.add_argument("--blocks", type=int, default=12)
    p.add_argument("--cycles", type=int, default=48)
    args = p.parse_args()
    root = args.out.resolve()
    machine = platform.machine()
    if platform.system() == "Darwin":
        cpu = output("sysctl", "-n", "machdep.cpu.brand_string", text=True).strip()
    else:
        cpu = next((line.partition(":")[2].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                    if line.startswith("model name")), machine)
    configs = {}
    for mode in ("stock", "vive"):
        cfg = dict(line.split("=", 1) for line in (root / mode / "ffbuild/config.mak").read_text().splitlines()
                   if "=" in line and not line.startswith("#"))
        configs[mode] = {"flags": cfg["FFMPEG_CONFIGURATION"].replace(str(HERE), "$VIVE_UPSTREAM")
                                           .replace(str(root), "$FFMPEG_BUILD"),
                         "ffmpeg_bytes": (root / mode / "ffmpeg").stat().st_size}
    report = {"cpu":cpu, "builds":configs, "ffmpeg_release":"8.1.1", "ffmpeg_revision":PIN, "machine":platform.machine(),
              "system":platform.system(), "compiler":output(args.cc,"--version",text=True).splitlines()[0],
              "native_symbols":prove_registration(root), "fate":fate(root, args.samples.resolve() if args.samples else None)}
    summaries = []
    with tempfile.TemporaryDirectory(prefix="vive-ima-ffmpeg-") as d:
        temp = Path(d)
        api = {mode:api_binary(root, mode, temp, args.cc) for mode in ("stock","vive")}
        cases = {(ch, align):write_encoded(root/"stock/ffmpeg", temp, ch, align) for ch,align in CASES}
        for (channels, align), (source, raw, count) in cases.items():
            decoded = successful(decode(root/"stock/ffmpeg", source))
            assert successful(decode(root/"vive/ffmpeg", source)) == decoded
            assert len(decoded) == 2 * channels * count * 17
            for mode in ("stock","vive"):
                frames = json.loads(output(root/mode/"ffprobe", "-v", "error", "-select_streams", "a", "-show_frames",
                                           "-show_entries", "frame=nb_samples,sample_fmt,channels", "-of", "json", source))["frames"]
                assert len(frames)==17 and all((f["sample_fmt"],f["nb_samples"],f["channels"])==("s16p",count,channels) for f in frames)
                pcm = temp/f"{mode}-{channels}-{align}.pcm"
                _, packets, actual_samples, _ = map(int,output(api[mode],raw,str(align),str(channels),"1",pcm,text=True).split())
                assert (packets,actual_samples,pcm.read_bytes()) == (17, count*17, decoded)
            summaries.append(dict(channels=channels,block_bytes=align,packets=17, samples_per_plane=count,
                                  pcm_bytes=len(decoded), format="s16p", grouped_api_packets=9, independent_planes=True, padding_untouched=True))
        report["stock_encoded_multiblock"] = summaries
        report["edges"] = check_edges(root,temp,cases,negative_binary(root,temp))
        report["edges"]["short_final_packets"] = packet_tails(root,temp)
        endian = temp / "endian"
        run(args.cc, "-std=c11", "-O2", "-I", HERE, "-I", root/"src-vive", "-I", root/"vive",
            HERE/"ima_endian.c", root/"link/libvive_ima.a", "-o", endian)
        run(endian)
        report["edges"]["simulated_big_endian_planes"] = True
        if args.profile:
            assert args.blocks>=4 and args.blocks % 2 == 0 and args.cycles>0
            report["profile"] = profile(api,cases,args.blocks,args.cycles)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2)+"\n")
    print(f"{len(report['fate']['executions_per_build'])} upstream FATE cases in each build; 4 multi-block S16P comparisons; "
          f"{len(report['edges']['failed_native_controls'])} native refusal/short-write controls; "
          f"{len(report['edges']['stock_only_depths'])} passes through the original 2/3/5-bit decoder.")
    if args.profile:
        for row in report['profile']['ratios']:
            print(f"{row['channels']}ch block {row['block_bytes']}: Vive/stock {row['median_vive_over_stock']:.3f}× "
                  f"[{row['q25']:.3f}, {row['q75']:.3f}]")


if __name__ == "__main__":
    main()
