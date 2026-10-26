"""Compare the pinned registered FLAC encoders, their metadata, and independent PCM decoders."""
import argparse
import hashlib
import io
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
from flac_encode_build import OUT, REPO
from flac_upstream_check import fate, RELEASE, REVISION
from qoi_upstream_check import link_line

CASES = ((1, 256), (2, 256), (1, 4096), (2, 4096))


def run(args, **kw):
    return subprocess.run(args, check=True, **kw)


def succeeded(result):
    if result.returncode:
        raise RuntimeError(result.stderr.decode(errors="replace"))
    return result.stdout


def profile_input(channels, samples, shape, bits=16):
    rng = random.Random(3421)
    values = []
    for i in range(samples):
        for ch in range(channels):
            if shape == "constant":
                v = -1248 if ch % 2 else 1617
            elif shape == "ramp":
                v = (i * 31) % 40000 - 20000 + 5 * ch
            elif shape == "noise":
                v = rng.randrange(-32768, 32768)
            else:
                v = (i * 87) % 27000 - 13500 + (i * 493) % 10000 - 5000
                v += (ch + 1) * ((i * 103) % 2400 - 1200) + rng.randrange(-16, 17)
            if bits == 24:
                v = v * 251 + ((i + ch) % 251)
            values.append(v.to_bytes(bits // 8, "little", signed=True))
    return b"".join(values)


def packet_api(exe, raw, ch, rate, block, cycles, target, **env):
    return subprocess.run([exe, raw, str(ch), str(rate), str(block), str(cycles), target],
                          env=os.environ | env, capture_output=True)


def clients(root, temp, cc):
    executables, symbols = {}, {}
    probe = temp / "refusal.o"
    run([cc, "-std=c11", "-O2", "-c", HERE / "flac_encode_refusal.c", "-o", probe])
    for name in ("stock", "vive", "probe"):
        base = root / ("stock" if name == "stock" else "vive")
        if name != "probe":
            nm = subprocess.check_output(["nm", "-u", base / "libavcodec/flacenc.o"], text=True)
            symbols[name] = "vive_flac_encode_frame" in nm
            assert symbols[name] == (name == "vive")
        config = dict(row.split("=", 1) for row in (base / "ffbuild/config.mak").read_text().splitlines()
                      if "=" in row and not row.startswith("#"))
        cmd = [cc, "-std=c11", "-O3", "-I", base, "-I", (base / "src").resolve(),
               HERE / "flac_encode_api.c", base / "libavcodec/libavcodec.a", base / "libavutil/libavutil.a",
               "-L" + str(root / "link")]
        for lib in ("avcodec", "avutil"):
            cmd += [probe if name == "probe" and token == "-lvive_flac_encode" else token
                    for token in shlex.split(config["EXTRALIBS-" + lib])]
        executables[name] = temp / ("api-" + name)
        run([*cmd, "-o", executables[name]])
    cmd = link_line(root / "vive")
    assert cmd.count("-lvive_flac_encode") == 1
    cmd[cmd.index("-lvive_flac_encode")] = str(probe)
    executables["ffmpeg-probe"] = temp / "ffmpeg-probe"
    cmd[cmd.index("ffmpeg_g")] = str(executables["ffmpeg-probe"])
    run(cmd, cwd=root / "vive")
    return executables, symbols


def encode(exe, pcm, ch, rate, block, path=None, bits=16, options=(), **extra_env):
    dst = path if path else "pipe:1"
    args = [exe, "-nostdin", "-v", "error", "-xerror", "-y", "-f", f"s{bits}le", "-ar", str(rate),
            "-ac", str(ch), *(["-ch_layout", "3.0"] if ch == 3 else []), "-i", "pipe:0", "-c:a", "flac",
            "-frame_size", str(block), *options, "-f", "flac", dst]
    return subprocess.run(args, input=pcm, env=os.environ | extra_env, capture_output=True)


def stock_decode(exe, flac, bits=16):
    return subprocess.check_output([exe, "-v", "error", "-xerror", "-f", "flac", "-i", "pipe:0",
                                   "-c:a", f"pcm_s{bits}le", "-f", f"s{bits}le", "pipe:1"], input=flac)


def independent(flac, pcm, ch, rate):
    import soundfile as sf
    with sf.SoundFile(io.BytesIO(flac)) as file:
        assert (file.channels, file.samplerate) == (ch, rate)
        # Use libsndfile's sequential read. The Python convenience wrapper
        # seeks after reading and cannot seek to EOF on a live FLAC stream.
        count = len(pcm) // (2 * ch)
        data = sf._ffi.new("short[]", (count + 1) * ch)
        got = sf._snd.sf_readf_short(file._file, data, count + 1)
        assert got == count and sf._snd.sf_error(file._file) == 0
        decoded = struct.pack("<" + "h" * (got * ch), *data[0:got * ch])
        assert decoded == pcm, (file.format, ch, rate)


def streaminfo(flac):
    assert flac[:5] in (b"fLaC\x00", b"fLaC\x80") and flac[5:8] == b"\x00\x00\x22"
    data = flac[8:42]
    props = int.from_bytes(data[10:18], "big")
    return dict(min_block=int.from_bytes(data[0:2], "big"), max_block=int.from_bytes(data[2:4], "big"),
                min_bytes=int.from_bytes(data[4:7], "big"), max_bytes=int.from_bytes(data[7:10], "big"),
                rate=props >> 44, channels=1 + (props >> 41 & 7), bits=1 + (props >> 36 & 31),
                samples=props & ((1 << 36)-1), md5=data[18:34].hex())


def packet_sizes(stock, flac):
    j = json.loads(subprocess.check_output([stock / "ffprobe", "-v", "error", "-f", "flac",
                        "-show_packets", "-show_entries", "packet=size", "-of", "json", flac]))
    return [int(p["size"]) for p in j.get("packets", ())]


def corpus(root, apis, temp):
    stock = root / "stock"
    comparisons = []
    for ch, block, total, rate, shape in [(1, 16, 1, 12347, "constant"), (2, 32, 31, 44100, "ramp"),
            (2, 16, 16*130+1, 48000, "texture"), (1, 256, 256*8+3, 44100, "noise"),
            (2, 256, 256*8+1, 44100, "constant"), (1, 4096, 4096*8, 48000, "ramp"),
            (2, 4096, 4096*8, 44100, "texture"), (2, 4096, 4096*8, 44100, "noise")]:
        pcm = profile_input(ch, total, shape)
        raw = temp / f"{ch}-{block}-{shape}.s16le"
        raw.write_bytes(pcm)
        info_by_mode = {}
        sizes = {}
        for name in ("stock", "vive"):
            ff = root / name / "ffmpeg"
            path = temp / f"{name}-{ch}-{block}-{shape}.flac"
            succeeded(encode(ff, pcm, ch, rate, block, path))
            stream = path.read_bytes()
            info = streaminfo(stream)
            assert (info["samples"], info["channels"], info["rate"], info["bits"]) == (total, ch, rate, 16)
            assert info["md5"] == hashlib.md5(pcm).hexdigest() and info["max_block"] == block
            assert stock_decode(stock / "ffmpeg", stream) == pcm
            independent(stream, pcm, ch, rate)
            packet_lengths = packet_sizes(stock, path)
            assert len(packet_lengths) == (total + block - 1) // block
            assert (min(packet_lengths),max(packet_lengths)) == (info["min_bytes"],info["max_bytes"])
            sizes[name] = sum(packet_lengths)
            info_by_mode[name] = [info["min_bytes"],info["max_bytes"], len(stream)]
            out = temp / f"api-{name}-{ch}-{block}-{shape}.flac"
            _, _, frames, samples, payload, _ = map(int, succeeded(packet_api(apis[name], raw, ch, rate, block, 1, out)).split())
            assert (frames, samples, payload) == (len(packet_lengths), total, sum(packet_lengths))
            assert streaminfo(out.read_bytes()) == info
            independent(out.read_bytes(), pcm, ch, rate)
            stream = succeeded(encode(ff, pcm, ch, rate, block))
            live = streaminfo(stream)
            assert live["samples"] == 0 and live["md5"] == "00"*16
            assert stock_decode(stock / "ffmpeg", stream) == pcm
            independent(stream, pcm, ch, rate)
        comparisons.append(dict(channels=ch, block_samples=block, samples=total, sample_rate=rate, signal=shape,
                                pcm_bytes=len(pcm), payload_bytes=sizes, stream_min_max_file=info_by_mode,
                                packets=(total + block - 1) // block))
    return comparisons


def refusals(root, apis, temp):
    raw = temp / "refusal.s16le"
    pcm = profile_input(2, 256, "texture")
    raw.write_bytes(pcm)
    errors = {}
    for mode in ("refuse", "short", "zero", "tiny", "over", "wide-pcm"):
        result = packet_api(apis["probe"], raw, 2, 44100, 256, 1, "-", VIVE_FLAC_ENCODE_PROBE=mode)
        message = result.stderr.decode(errors="replace")
        assert result.returncode == 23 and "published 0 packets" in message and "Vive FLAC encode 0" in message, message
        wanted = "Invalid data" if mode == "refuse" else "external"
        assert wanted.lower() in message.lower(), message
        errors[mode] = "INVALIDDATA" if mode == "refuse" else "EXTERNAL"
    for name in ("stock", "vive"):
        result = packet_api(apis[name], raw, 2, 44100, 256, 1, "-", VIVE_FLAC_ENCODE_DENY_HOST="1")
        message = result.stderr.decode(errors="replace")
        assert result.returncode == 23 and "published 0 packets" in message and "Cannot allocate memory" in message
    errors["host_packet_allocation"] = "ENOMEM from both AVCodec builds, zero packets issued"
    # The muxer already wrote the fLaC header. The failed encoder must add no audio frame.
    cli = encode(apis["ffmpeg-probe"], pcm, 2, 44100, 256, VIVE_FLAC_ENCODE_PROBE="refuse")
    assert cli.returncode and b"Vive FLAC encode 0" in cli.stderr
    records = temp / "refusing.flac"; records.write_bytes(cli.stdout)
    assert not packet_sizes(root / "stock", records)
    return errors


def selected_paths(root, apis, temp, samples):
    empty = []
    for mode in ("stock", "vive"):
        ff = root / mode / "ffmpeg"
        file = temp / ("empty-" + mode + ".flac")
        succeeded(encode(ff, b"", 1, 44100, 256, file))
        assert not packet_sizes(root / "stock", file)
        empty.append(succeeded(encode(ff, b"", 1, 44100, 256)))
    assert empty[0] == empty[1]
    selected = {"empty_pipe_bytes":len(empty[0]), "empty_file_audio_packets":0}
    if samples:
        path = samples / "audio-reference/chorusnoise_2ch_44kHz_s16.wav"
        # fate-flac-rice-params uses the default encoder options on this file.
        result = subprocess.run([apis["ffmpeg-probe"], "-nostdin", "-v","error","-xerror",
                                 "-i", path, "-c:a","flac","-flags","+bitexact","-f","flac","pipe:1"],
                                env=os.environ | {"VIVE_FLAC_ENCODE_PROBE":"refuse"}, capture_output=True)
        assert result.returncode and b"Vive FLAC encode 0 ch=2" in result.stderr, result.stderr
        selected["official_default_sample_reaches_vive"] = path.name
    return selected


def fallback(root, apis):
    rows = []
    for ch, bits, options in [(2, 16, ("-compression_level", "0")), (2, 16, ("-compression_level", "5")),
            (2, 16, ("-lpc_type", "fixed")), (2, 16, ("-lpc_type", "cholesky")),
            (2, 16, ("-ch_mode", "left_side")), (2, 16, ("-exact_rice_parameters", "1")),
            (2, 16, ("-prediction_order_method", "log")), (2, 16, ("-min_partition_order", "1", "-max_partition_order", "3")),
            (2, 16, ("-lpc_coeff_precision", "13")), (2, 16, ("-multi_dim_quant", "1")),
            (3, 16, ()), (2, 24, ())]:
        pcm = profile_input(ch, 517, "texture", bits)
        params = dict(ch=ch, rate=44100, block=256, bits=bits, options=options)
        baseline = succeeded(encode(root / "stock/ffmpeg", pcm, **params))
        assert succeeded(encode(root / "vive/ffmpeg", pcm, **params)) == baseline
        probe = encode(apis["ffmpeg-probe"], pcm, **params, VIVE_FLAC_ENCODE_PROBE="refuse")
        assert succeeded(probe) == baseline and b"Vive FLAC" not in probe.stderr, (options, probe.stderr)
        assert stock_decode(root / "stock/ffmpeg", baseline, bits) == pcm
        rows.append(dict(channels=ch, bits=bits, options=list(options)))
    return rows


def sanitize(root, cc, temp, vive_root):
    build = root / "vive"
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    make = subprocess.check_output(["make", "-nsW", "src/libavcodec/flacenc.c", "V=1",
                                    "libavcodec/flacenc.o"], cwd=build, text=True)
    cmd, = [shlex.split(line) for line in make.splitlines() if " -o libavcodec/flacenc.o " in line]
    cmd[cmd.index("-MF") + 1] = str(temp / "encode.d")
    codec = temp / "san-codec.o"; cmd[cmd.index("-o") + 1] = str(codec)
    run([*cmd, *flags], cwd=build)
    checked, client = temp / "san-checked.o", temp / "san-api.o"
    run([cc, "-O2", "-g", "-std=c11", *flags, "-I", vive_root / "core/runtime", "-c",
         root / "link/flac_encode_frame.c", "-o", checked])
    run([cc, "-O2", "-std=c11", *flags, "-I", build, "-I", (build / "src").resolve(),
         "-c", HERE / "flac_encode_api.c", "-o", client])
    original = link_line(build)
    cmd = [v for v in original if not (v.startswith("fftools/") and v.endswith(".o"))]
    exe = temp / "san-api"
    pos = cmd.index("ffmpeg_g")
    cmd[pos:pos+1] = [str(exe), str(client), str(codec)]
    cmd[cmd.index("-lvive_flac_encode")] = str(checked)
    run([*cmd, *flags], cwd=build)
    for ch, block in CASES:
        pcm = profile_input(ch, block * 2 + 1, "texture")
        raw = temp / "san.raw"; raw.write_bytes(pcm)
        flac = temp / "san.flac"
        result = packet_api(exe, raw, ch, 44100, block, 1, flac)
        assert tuple(map(int, succeeded(result).split()))[2:4] == (3, block*2+1)
        independent(flac.read_bytes(), pcm, ch, 44100)
    return dict(instrumented=["registered FFmpeg flacenc.o", "checked flac_encode_frame.o", "AVCodec client"],
                sanitizers=["address", "undefined"], cases=4)


def profile(apis, temp, pairs, target_samples):
    observations = []
    sources = {}
    for ch, block in CASES:
        raw = temp / f"time-{ch}-{block}.raw"
        raw.write_bytes(profile_input(ch, 8*block, "texture"))
        sources[ch, block] = raw
    rng = random.Random(20261026)
    for pair in range(pairs):
        conditions = list(enumerate(CASES))
        rng.shuffle(conditions)
        for i, (ch, block) in conditions:
            modes = ("stock", "vive") if (pair+i)%2 == 0 else ("vive", "stock")
            cycles = max(1, target_samples//(8*block))
            timings, ticks, sizes, digests = {}, {}, {}, {}
            for mode in modes:
                outcome = packet_api(apis[mode], sources[ch,block], ch, 44100, block, cycles, "-")
                elapsed, elapsed_cycles, packets, samples, payload, digest = map(int, succeeded(outcome).split())
                assert (packets, samples) == (8*cycles,8*block*cycles)
                timings[mode], ticks[mode], sizes[mode], digests[mode] = elapsed, elapsed_cycles or None, payload, digest
            observations.append(dict(pair=pair, channels=ch, frame_samples=block, order=list(modes),
                                     nanoseconds=timings, cpu_cycles=ticks, payload_bytes=sizes, sampled_crcs=digests, passes=cycles,
                                     packets=packets, source_samples_per_channel=samples))
    summary = []
    for ch, block in CASES:
        rows = [r for r in observations if (r["channels"],r["frame_samples"]) == (ch,block)]
        ratios = [r["nanoseconds"]["vive"]/r["nanoseconds"]["stock"] for r in rows]
        q1, _, q3 = statistics.quantiles(ratios, method="inclusive")
        for mode in ("stock", "vive"):
            assert len({(r["payload_bytes"][mode], r["sampled_crcs"][mode]) for r in rows}) == 1
        cycle_ratios = [r["cpu_cycles"]["vive"] / r["cpu_cycles"]["stock"] for r in rows
                        if all(r["cpu_cycles"].values())]
        summary.append(dict(channels=ch, frame_samples=block, median_vive_over_stock=statistics.median(ratios),
                            median_paired_cpu_cycles=statistics.median(cycle_ratios) if cycle_ratios else None,
                            q25=q1,q75=q3, stock_ms=statistics.median(r["nanoseconds"]["stock"] for r in rows)/1e6,
                            vive_ms=statistics.median(r["nanoseconds"]["vive"] for r in rows)/1e6,
                            payload_vive_over_stock=rows[0]["payload_bytes"]["vive"]/rows[0]["payload_bytes"]["stock"]))
    return dict(pairs=pairs, order_seed=20261026, samples_per_channel_target=target_samples,
                warmup_corpus_passes=1, cycle_counter="proc_pid_rusage RUSAGE_INFO_V4 ri_cycles on macOS",
                summary=summary, observations=observations)


def main():
    import soundfile
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--samples", type=Path, help="official FATE samples tree with audio-reference/")
    p.add_argument("--vive-root", type=Path, default=REPO)
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--profile", action="store_true")
    p.add_argument("--pairs", type=int, default=12)
    p.add_argument("--target-samples", type=int, default=131072)
    p.add_argument("--report", type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = p.parse_args()
    root = args.out.resolve()
    results = fate(root, args.samples)
    with tempfile.TemporaryDirectory(prefix="vive-flac-encoder-") as directory:
        temp = Path(directory)
        apis, symbols = clients(root, temp, args.cc)
        configs = {}
        for name in ("stock", "vive"):
            version = subprocess.check_output([root / name / "ffmpeg", "-version"], text=True).splitlines()
            assert version[0].startswith(f"ffmpeg version {RELEASE} ")
            configs[name] = version[2].removeprefix("configuration: ").replace(str(root), "$BUILD")
        report = dict(ffmpeg_release=RELEASE, ffmpeg_revision=REVISION, configurations=configs, fate=results,
                      executable_bytes={name:(root/name/"ffmpeg").stat().st_size for name in ("stock","vive")},
                      flacenc_object_uses_checked_export=symbols,
                      independent_decoder=f"libsndfile {soundfile.__libsndfile_version__} via soundfile {soundfile.__version__}",
                      os=f"{platform.system()} {platform.release()}", arch=platform.machine(),
                      cpu=(subprocess.check_output(["sysctl","-n","machdep.cpu.brand_string"],text=True).strip()
                           if platform.system()=="Darwin" else platform.processor()),
                      compiler=subprocess.check_output([args.cc,"--version"],text=True).splitlines()[0],
                      differential=corpus(root,apis,temp), errors=refusals(root,apis,temp),
                      selected_paths=selected_paths(root,apis,temp,args.samples),
                      stock_fallbacks=fallback(root,apis))
        if args.sanitize:
            report["sanitizers"] = sanitize(root,args.cc,temp,args.vive_root.resolve())
        if args.profile:
            report["profile"] = profile(apis,temp,args.pairs,args.target_samples)
    if args.report:
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report.get("profile",{}).get("summary",report["errors"]),indent=2))


if __name__ == "__main__":
    main()
