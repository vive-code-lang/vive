"""Exercise FFmpeg n8.1.1's registered FLAC decoder with its normal and checked backends."""
import argparse
import ctypes as C
from dataclasses import dataclass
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
from flac_build import OUT, REPO
from qoi_upstream_check import link_line
sys.path.insert(0, str(HERE.parent))
from flac_check import crc, footer, raw_frame, stream_for
from flac_precision_check import DEPTH_CODE, MASKS, RATE, authored, sample_bytes
from reference import RELEASE, REVISION

FATE = tuple("fate-" + name for name in (
    "acodec-flac", "acodec-flac-exact-rice", "seek-acodec-flac", "flac-16-chmode-indep",
    "flac-16-chmode-left_side", "flac-16-chmode-mid_side", "flac-16-chmode-right_side",
    "flac-16-fixed", "flac-16-lpc-cholesky", "flac-16-lpc-levinson",
    "flac-rice-params", "flac-24-comp-8", "flac-32-wasted-bits"))
CASES = ((1, 256), (2, 256), (1, 4096), (2, 4096))


def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)


def success(result):
    if result.returncode:
        raise RuntimeError(result.stderr.decode(errors="replace"))
    return result.stdout


def compile_clients(root, cc, temp, vive_root=REPO):
    obj = {}
    for name, args in {
        "probe": [HERE / "flac_refusal.c"],
        "allocation": ["-I", vive_root / "core/runtime", "-include", HERE / "flac_alloc.h",
                       root / "link/flac_frame.c"],
    }.items():
        obj[name] = temp / (name + ".o")
        run(cc, "-std=c11", "-O3", "-c", *args, "-o", obj[name])
    clients, syms = {}, {}
    for name in ("stock", "vive", "probe", "allocation"):
        build = root / ("stock" if name == "stock" else "vive")
        config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                      if "=" in line and not line.startswith("#"))
        if name in ("stock", "vive"):
            undefined = subprocess.check_output(["nm", "-u", build / "libavcodec/flacdec.o"], text=True)
            syms[name] = "vive_flac_frame" in undefined
            assert syms[name] == (name == "vive")
        clients[name] = temp / ("api-" + name)
        cmd = [cc, "-std=c11", "-O3", *(["-DSTOCK_PADDING=1"] if name in ("stock", "probe") else []), "-I", build, "-I", (build / "src").resolve(),
               HERE / "flac_api.c", build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
               "-L" + str(root / "link")]
        for lib in ("avcodec", "avutil"):
            cmd.extend(obj[name] if name in obj and token == "-lvive_flac" else token
                       for token in shlex.split(config["EXTRALIBS-" + lib]))
        run(*cmd, "-o", clients[name])
    link = link_line(root / "vive")
    assert link.count("-lvive_flac") == 1
    link[link.index("-lvive_flac")] = str(obj["probe"])
    clients["ffmpeg-probe"] = temp / "ffmpeg-probe"
    link[link.index("ffmpeg_g")] = str(clients["ffmpeg-probe"])
    run(*link, cwd=root / "vive")
    return clients, syms


def batch(path, packets):
    path.write_bytes(b"".join(struct.pack("<I", len(frame)) + frame for frame in packets))
    return path


def decode(exe, flac, bits=16, env=None):
    return subprocess.run([exe, "-v", "error", "-xerror", "-c:a", "flac", "-i", flac,
                           "-c:a", f"pcm_s{bits}le", "-f", f"s{bits}le", "pipe:1"],
                          env=os.environ | (env or {}), capture_output=True)


@dataclass
class Fixture:
    file: Path
    info: Path
    batch: Path
    frames: list
    pcm: bytes
    channels: int
    block: int
    bits: int


def fixture(stock, temp, channels, block, bits=16):
    file = temp / f"c{channels}-b{block}-s{bits}.flac"
    count = block * 8
    # Correlated but distinct channels exercise lossless prediction. Avoid a
    # constant, impulse, modulo ramp or incompressible random-only benchmark.
    rng = random.Random(3421)
    signal = []
    for i in range(count):
        base = ((i * 87) % 27000 - 13500) + ((i * 493) % 10000 - 5000)
        for ch in range(channels):
            value = base + (ch + 1) * ((i * 103) % 2400 - 1200) + rng.randrange(-16, 17)
            signal.append(value if bits == 16 else value * 253 + ((i + ch) % 251))
    pcm = b"".join(x.to_bytes(bits // 8, "little", signed=True) for x in signal)
    run(stock / "ffmpeg", "-nostdin", "-v", "error", "-f", f"s{bits}le", "-ar", "44100",
        "-ac", str(channels), *(["-ch_layout", "3.0"] if channels == 3 else []),
        "-i", "pipe:0", "-c:a", "flac", "-frame_size", str(block),
        "-compression_level", "5", file, input=pcm)
    return encoded_fixture(stock, file, pcm, channels, block, bits)


def encoded_fixture(stock, file, pcm, channels, block, bits):
    packets = json.loads(subprocess.check_output([
        stock / "ffprobe", "-v", "error", "-show_packets", "-show_entries", "packet=pos,size",
        "-of", "json", file]))["packets"]
    data = file.read_bytes()
    assert data[:4] == b"fLaC" and data[4] & 127 == 0 and int.from_bytes(data[5:8], "big") == 34
    frames = [data[int(p["pos"]):int(p["pos"]) + int(p["size"])] for p in packets]
    assert len(frames) == 8
    info = file.with_suffix(".streaminfo")
    info.write_bytes(data[8:42])
    return Fixture(file, info, batch(file.with_suffix(".packets"), frames), frames, pcm, channels, block, bits)


def api(exe, packets, info, fmt, dest, cycles=1, **env):
    return subprocess.run([exe, packets, info, fmt, str(cycles), dest],
                          env=os.environ | env, capture_output=True)


def observed(result):
    return tuple(map(int, success(result).split()))


def rejected(result, pcm, marker=None):
    stderr = result.stderr.decode(errors="replace")
    assert result.returncode == 23 and "published 0 frames" in stderr, stderr
    assert pcm.read_bytes() == b""
    if marker:
        assert marker in stderr, stderr
    return stderr


def valid_matrix(root, clients, temp, fixtures):
    rows = []
    target = temp / "decoded.raw"
    for item in fixtures:
        stock, vive = (success(decode(root / kind / "ffmpeg", item.file)) for kind in ("stock", "vive"))
        assert stock == vive == item.pcm
        formats = []
        for fmt in ("s16", "s16p", "s32", "s32p"):
            expected = (item.pcm if fmt.startswith("s16") else
                        b"".join(b"\0\0" + item.pcm[p:p+2] for p in range(0, len(item.pcm), 2)))
            results = []
            for kind in ("stock", "vive"):
                results.append(observed(api(clients[kind], item.batch, item.info, fmt, target))[1:])
                assert target.read_bytes() == expected, (item.file, fmt, kind)
            assert results[0] == results[1] and results[0][:2] == (8, 8 * item.block)
            formats.append(fmt)
        # A/V framework must resubmit the unconsumed tail of coalesced packet data.
        grouped = batch(temp / "grouped", [item.frames[i] + item.frames[i+1] for i in range(0, 8, 2)])
        for kind in ("stock", "vive"):
            assert observed(api(clients[kind], grouped, item.info, "s16", target))[1:3] == (8, 8 * item.block)
            assert target.read_bytes() == item.pcm
        rows.append(dict(channels=item.channels, samples_per_channel=item.block, packets=len(item.frames),
                         packet_bytes=[len(p) for p in item.frames], layouts=formats))
    return rows


def partition_boundary(root, clients, temp):
    stock = root / "stock"
    pcm = b"".join(struct.pack("<h", (i * 33) % 20000 - 10000) for i in range(8 * 4096))
    records, fixtures = [], []
    for partition_order in (6, 7):
        file = temp / f"lpc32-rice{partition_order}.flac"
        run(stock / "ffmpeg", "-nostdin", "-v", "error", "-f", "s16le", "-ar", "44100",
            "-ac", "1", "-i", "pipe:0", "-frame_size", "4096", "-c:a", "flac",
            "-compression_level", "8", "-lpc_type", "levinson", "-min_prediction_order", "32",
            "-max_prediction_order", "32", "-min_partition_order", str(partition_order),
            "-max_partition_order", str(partition_order), file, input=pcm)
        item = encoded_fixture(stock, file, pcm, 1, 4096, 16)
        # Inspect only this pinned encoder's first LPC32 header. These fixtures
        # start at frame number zero and have neither wasted bits nor a side channel.
        first = item.frames[0]
        assert first[4] == 0
        start = 6 + {6: 1, 7: 2}.get(first[2] >> 4, 0) + {12: 1, 13: 2, 14: 2}.get(first[2] & 15, 0)
        assert first[start] == 0x7e
        bits = "".join(f"{byte:08b}" for byte in first[start+1:start+140])
        precision = int(bits[32*16:32*16+4], 2) + 1
        pos = 32*16 + 4 + 5 + 32 * precision
        assert int(bits[pos+2:pos+6], 2) == partition_order
        for kind in ("stock", "vive"):
            assert success(decode(root / kind / "ffmpeg", item.file)) == pcm
            target = temp / "partition.pcm"
            assert observed(api(clients[kind], item.batch, item.info, "s16", target))[1:3] == (8, 32768)
            assert target.read_bytes() == pcm
        fixtures.append(item)
        records.append(dict(partition_order=partition_order, predictor_order=32,
                            first_partition_residuals=(4096 >> partition_order) - 32,
                            scope="RFC 9639" if partition_order == 6 else "FFmpeg interoperability",
                            packets=len(item.frames), first_packet_bytes=len(first), pcm_bytes=len(pcm)))
    return records, fixtures


def named_results(root, cc, temp, item):
    # Directly test the same checked object linked by FFmpeg, including its
    # transactional host-result pointers before the AVCodec consumes them.
    library = temp / "libflac-counts.so"
    run(cc, "-shared", root / "link/flac_frame.o", "-o", library)
    word = C.c_uint64
    pointer = C.POINTER(word)
    call = C.CDLL(str(library)).vive_flac_frame
    call.argtypes = [C.c_void_p, C.c_size_t, C.c_void_p, C.c_size_t,
                     word, word, word, word, pointer, pointer]
    call.restype = C.c_bool
    packet = item.frames[0]
    source = packet + item.frames[1]
    pcm = item.pcm[:item.channels * item.block * 2]
    sentinels = (0xdecaf00011223344, 0xc0ffee9988776655)
    modes = ("valid", "bad-crc", "short-pcm", "aliased-results", "result-in-pcm",
             "null-pcm-result", "null-consumed-result")
    for mode in modes:
        data = (packet[:-1] + bytes([packet[-1] ^ 1]) if mode == "bad-crc" else source)
        encoded = C.create_string_buffer(data)
        buffer = (C.c_uint8 * (len(pcm) + 16))(*([0xa5] * (len(pcm) + 16)))
        first, second = word(sentinels[0]), word(sentinels[1])
        p = C.pointer(first)
        q = C.pointer(second)
        if mode == "aliased-results":
            q = p
        if mode == "result-in-pcm":
            q = C.cast(buffer, pointer)
        if mode == "null-pcm-result":
            p = None
        if mode == "null-consumed-result":
            q = None
        capacity = len(pcm) - (mode == "short-pcm")
        ok = call(encoded, len(data), buffer, capacity, item.channels, 44100, 16,
                  item.block, p, q)
        assert ok == (mode == "valid"), mode
        if ok:
            assert (first.value, second.value) == (len(pcm), len(packet))
            assert bytes(buffer) == pcm + b"\xa5" * 16
        else:
            assert (first.value, second.value) == sentinels and bytes(buffer) == b"\xa5" * len(buffer), mode
    return dict(order=["pcmBytes", "consumedBytes"], success=[len(pcm), len(packet)], cases=list(modes))


def strict_and_refusal(root, clients, temp):
    target = temp / "error.pcm"
    packet, _ = raw_frame(1, 256, [[-3000], [1400]])
    info_bytes = stream_for(packet, 256, 2)[8:42]
    info = temp / "known.streaminfo"
    info.write_bytes(info_bytes)
    original = struct.pack("<hh", -3000, 1400) * 256
    packets = batch(temp / "known.frames", [packet])
    errors = {}
    for mode, message in (("refuse", "Invalid data found"), ("short", "external"),
                          ("zero", "external"), ("over", "external"),
                          ("wide-pcm", "external"), ("wide-consumed", "external")):
        err = rejected(api(clients["probe"], packets, info, "s16", target, VIVE_FLAC_PROBE=mode),
                       target, f"Vive FLAC {mode} ch=2 max=256")
        assert message.lower() in err.lower()
        errors[mode] = "invalid data" if mode == "refuse" else "invalid returned byte count"
    fakefile = temp / "known.flac"
    fakefile.write_bytes(stream_for(packet, 256, 2))
    cli = decode(clients["ffmpeg-probe"], fakefile, env={"VIVE_FLAC_PROBE": "refuse"})
    assert cli.returncode and not cli.stdout and b"Vive FLAC refuse ch=2 max=256" in cli.stderr, cli
    for kind in ("stock", "vive"):
        err = rejected(api(clients[kind], packets, info, "s16p", target, VIVE_FLAC_DENY_HOST="1"),
                       target, "host allocation denied")
        assert "Cannot allocate memory" in err
    errors["host_frame_allocation"] = "ENOMEM; no frame published in either build"
    final, _ = raw_frame(1, 1, [[-3000], [1400]])
    for kind in ("stock", "vive"):
        assert observed(api(clients[kind], batch(temp / "final", [final]), info, "s16", target))[1:3] == (1, 1)
        assert target.read_bytes() == original[:4]
    errors["one_sample_final_frame"] = "one stereo sample under maxBlock 256"
    capped = temp / "narrow.streaminfo"
    capped.write_bytes(bytes.fromhex("00100080") + info_bytes[4:])
    for kind in ("stock", "vive"):
        rejected(api(clients[kind], packets, capped, "s16", target), target, "blocksize")
    errors["over_stream_maximum"] = "both reject a 256-sample frame with maxBlock 128"
    for action, bad in [("crc8", packet[:6] + bytes([packet[6] ^ 1]) + packet[7:]),
                        ("crc16", packet[:-1] + bytes([packet[-1] ^ 1])),
                        ("truncated", packet[:-4])]:
        subset = batch(temp / ("bad-" + action), [bad])
        rejected(api(clients["vive"], subset, info, "s16", target), target)
        rejected(api(clients["stock"], subset, info, "s16", target, VIVE_FLAC_STRICT="1"), target)
        errors[action] = "checked default and strict stock reject"
        if action == "crc16":
            observed(api(clients["stock"], subset, info, "s16", target))
            assert target.read_bytes() == original
            errors[action] += "; default stock emits original samples"
    prelude = b"fLaC\x80\x00\x00\x22" + info_bytes
    inline = batch(temp / "inline", [prelude, packet])
    observed(api(clients["vive"], inline, "-", "s16p", target))
    assert target.read_bytes() == original
    rejected(api(clients["probe"], inline, "-", "s16p", target, VIVE_FLAC_PROBE="refuse"),
             target, "Vive FLAC refuse ch=2")
    errors["inline_streaminfo"] = "eligible through libavcodec packet metadata"
    trace = api(clients["allocation"], packets, info, "s16", target)
    observed(trace)
    assert target.read_bytes() == original
    attempts = trace.stderr.count(b"owner acquired")
    assert attempts == 2 and trace.stderr.count(b"owner released") == attempts, trace.stderr
    for ordinal in range(1, attempts + 1):
        err = rejected(api(clients["allocation"], packets, info, "s16", target,
                           VIVE_FLAC_DENY_OWNER=str(ordinal)), target, "owner denied")
        assert err.count("owner acquired") == err.count("owner released") == ordinal - 1
    errors["checked_owner_denials"] = list(range(1, attempts + 1))
    return errors


def fallback(clients, temp):
    results = []
    target = temp / "fallback.raw"
    def check(label, frames, info, fmt, expected, **env):
        args = (frames, info, fmt, target)
        for kind in ("stock", "probe", "vive"):
            result = api(clients[kind], *args, VIVE_FLAC_PROBE="refuse",
                         VIVE_FLAC_FALLBACK_PADDING="1", **env)
            observed(result)
            assert target.read_bytes() == expected and b"Vive FLAC" not in result.stderr, (label, result.stderr)
        results.append(label)
    raw, _ = raw_frame(0, 128, [[-37]])
    # Explicit rate (44.1 kHz) is required without stream metadata.
    head = bytearray(raw[:6])
    head[2] |= 9
    raw = footer(bytes(head) + bytes([crc(head, 8, 7)]) + raw[7:-2])
    packets = batch(temp / "native.frames", [raw, raw])
    expected = struct.pack("<h", -37) * 256
    check("missing STREAMINFO, two explicit frames", packets, "-", "s16", expected)
    info = temp / "native.streaminfo"
    info.write_bytes(stream_for(raw, 128, 1)[8:42])
    check("upstream legacy LPC option", packets, info, "s16", expected, VIVE_FLAC_OLD_LPC="1")
    info.write_bytes(b"\0\0" + info.read_bytes()[2:])
    check("unverified STREAMINFO lower bound", packets, info, "s16", expected)
    return results


def precision_matrix(clients, temp, depths=range(4, 33), channel_counts=range(1, 9), probe=None):
    info, packets, target = (temp / name for name in ("precision.info", "precision.batch", "precision.pcm"))
    formats = ("s16", "s16p", "s32", "s32p")
    assignments = set()
    frames = 0
    forced = 0
    for depth in depths:
        for channels in channel_counts:
            modes = (1, 8, 9, 10) if channels == 2 else (channels - 1,)
            assignments.update(modes)
            samples = [authored(depth, channels, mode, DEPTH_CODE.get(depth, 0)) for mode in modes]
            info.write_bytes(samples[0][0][8:42])
            # All stereo assignments share STREAMINFO. Coalesce their compressed frames
            # to exercise libavcodec resubmission using the checked consumed-byte count.
            batch(packets, [b"".join(stream[42:] for stream, _ in samples)])
            for fmt in formats:
                width = 4 if depth > 16 or fmt.startswith("s32") else 2
                actual = f"s{8 * width}" + ("p" if fmt.endswith("p") else "")
                expected = b"".join(sample_bytes(planes, depth, width) for _, planes in samples)
                trace = f"frame 18 {channels} {RATE} {actual} {MASKS[channels - 1]}".encode()
                for kind, exe in clients.items():
                    result = api(exe, packets, info, fmt, target, VIVE_FLAC_TRACE_FRAMES="1")
                    assert observed(result)[1:3] == (len(modes), 18 * len(modes))
                    assert [line for line in result.stderr.splitlines() if line.startswith(b"frame ")] == [trace] * len(modes)
                    assert target.read_bytes() == expected, (depth, channels, modes, fmt, kind)
            if probe:
                marker = f"Vive FLAC refuse ch={channels} max=18 bps={depth}"
                err = rejected(api(probe, packets, info, "s32", target, VIVE_FLAC_PROBE="refuse"), target, marker)
                assert err.count(marker) == 1
                forced += 1
            frames += len(modes)
    return dict(depths=list(depths), channels=list(channel_counts), assignments=sorted(assignments), frames=frames,
                layouts=list(formats), decoded_frames_per_build=frames * len(formats), refused_single_calls=forced)


def precision_routes(root, clients, temp):
    target = temp / "wide.pcm"
    encodes = []
    for channels, depth in ((2, 24), (3, 16)):
        item = fixture(root / "stock", temp, channels, 512, depth)
        marker = f"Vive FLAC refuse ch={channels} max=512 bps={depth}"
        packet_frames = []
        for kind in ("stock", "vive"):
            assert success(decode(root / kind / "ffmpeg", item.file, depth)) == item.pcm
            entries = "packet=pts,duration,size,pos:frame=pts,pkt_pos,pkt_size,nb_samples,sample_fmt,channels,channel_layout"
            records = json.loads(subprocess.check_output([root / kind / "ffprobe", "-v", "error", "-show_packets",
                                 "-show_frames", "-show_entries", entries, "-of", "json", item.file]))["packets_and_frames"]
            assert [int(r["size"]) for r in records if r["type"] == "packet"] == list(map(len, item.frames))
            assert [r["nb_samples"] for r in records if r["type"] == "frame"] == [item.block] * len(item.frames)
            packet_frames.append(records)
        assert packet_frames[0] == packet_frames[1]
        cli = decode(clients["ffmpeg-probe"], item.file, depth, {"VIVE_FLAC_PROBE": "refuse"})
        assert cli.returncode and not cli.stdout and marker.encode() in cli.stderr
        first = batch(temp / "encoded-first", [item.frames[0]])
        err = rejected(api(clients["probe"], first, item.info, "s32p", target, VIVE_FLAC_PROBE="refuse"),
                       target, marker)
        assert err.count(marker) == 1
        encodes.append(dict(channels=channels, bits=depth, frames=len(item.frames), packet_sizes=list(map(len, item.frames)),
                            packet_and_frame_metadata_matched=True, forced_calls=1))

    # A one-sample frame exposes a logical tail within FFmpeg's padded surround allocation.
    six, _ = raw_frame(5, 1, [[value] for value in (1, -2, 3, -4, 5, -6)])
    info = temp / "surround.info"
    info.write_bytes(stream_for(six, 256, 6)[8:42])
    for kind in ("stock", "vive"):
        assert observed(api(clients[kind], batch(temp / "six.frames", [six]), info, "s32", target))[1:3] == (1, 1)
        assert target.read_bytes() == b"".join(struct.pack("<i", v << 16) for v in (1, -2, 3, -4, 5, -6))

    stream, planes = authored(32, 8, 7, DEPTH_CODE[32])
    info.write_bytes(stream[8:42])
    packet = stream[42:]
    packets = batch(temp / "wide.frames", [packet])
    corrupt = batch(temp / "wide.bad", [packet[:-1] + bytes([packet[-1] ^ 1])])
    modes = ("refuse", "short", "zero", "over", "wide-pcm", "wide-consumed")
    for fmt, nplanes in (("s32", 1), ("s32p", 8)):
        untouched = {"VIVE_FLAC_CHECK_UNTOUCHED": "1"}
        for mode in modes:
            marker = f"Vive FLAC {mode} ch=8 max=18 bps=32"
            err = rejected(api(clients["probe"], packets, info, fmt, target, VIVE_FLAC_PROBE=mode, **untouched),
                           target, marker)
            assert err.count(marker) == 1 and err.count("untouched plane") == nplanes
            assert ("invalid data" if mode == "refuse" else "external") in err.lower()
        err = rejected(api(clients["vive"], corrupt, info, fmt, target, **untouched), target, "Invalid data")
        assert err.count("untouched plane") == nplanes
        for kind in ("stock", "probe", "vive"):
            err = rejected(api(clients[kind], packets, info, fmt, target, VIVE_FLAC_DENY_HOST="1",
                               VIVE_FLAC_PROBE="refuse"), target, "Cannot allocate memory")
            assert "Vive FLAC" not in err
        success_result = api(clients["allocation"], packets, info, fmt, target)
        assert observed(success_result)[1:3] == (1, 18) and target.read_bytes() == sample_bytes(planes, 32, 4)
        assert success_result.stderr.count(b"owner acquired") == success_result.stderr.count(b"owner released") == 2
        for ordinal in (1, 2):
            err = rejected(api(clients["allocation"], packets, info, fmt, target, VIVE_FLAC_DENY_OWNER=str(ordinal),
                               **untouched), target, "owner denied")
            assert err.count("untouched plane") == nplanes
            assert err.count("owner acquired") == err.count("owner released") == ordinal - 1
    return dict(stock_encodes=encodes, short_surround_samples=1, refusal_bits=32, refusal_channels=8,
                forced_results=list(modes), calls_per_result=1, checked_owner_denials=[1, 2],
                host_denial_before_callback=True, bad_crc=True, unchanged_host_planes={"s32": 1, "s32p": 8})


def sanitize(root, cc, temp, fixtures, vive_root, partition_fixtures):
    # Instrument the real patched decoder object and its checked archive entry.
    # The rest of libavcodec/libavutil stays the ordinary release build.
    build = root / "vive"
    make = subprocess.check_output(["make", "-nsW", "src/libavcodec/flacdec.c", "V=1",
                                    "libavcodec/flacdec.o"], cwd=build, text=True)
    command, = [shlex.split(line) for line in make.splitlines() if " -o libavcodec/flacdec.o " in line]
    command[command.index("-MF") + 1] = str(temp / "sanitize-decoder.d")
    decoder = temp / "sanitize-decoder.o"
    command[command.index("-o") + 1] = str(decoder)
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    run(*command, *flags, cwd=build)
    checked = temp / "sanitize-checked.o"
    run(cc, "-O2", "-g", "-std=c11", *flags, "-I", vive_root / "core/runtime", "-c",
        root / "link/flac_frame.c", "-o", checked)
    original = link_line(build)
    cmd = [token for token in original if not (token.startswith("fftools/") and token.endswith(".o"))]
    exe = temp / "sanitize-api"
    main = temp / "sanitize-main.o"
    run(cc, "-std=c11", "-O2", *flags, "-I", build, "-I", (build / "src").resolve(),
        "-c", HERE / "flac_api.c", "-o", main)
    pos = cmd.index("ffmpeg_g")
    cmd[pos:pos+1] = [str(exe), str(main), str(decoder)]
    cmd[cmd.index("-lvive_flac")] = str(checked)
    run(*cmd, *flags, cwd=build)
    pcm = temp / "sanitize.pcm"
    checks = 0
    for item in fixtures:
        for fmt in ("s16", "s16p", "s32", "s32p"):
            result = api(exe, item.batch, item.info, fmt, pcm)
            observed(result)
            expected = (item.pcm if fmt.startswith("s16") else
                        b"".join(b"\0\0" + item.pcm[p:p+2] for p in range(0, len(item.pcm), 2)))
            assert pcm.read_bytes() == expected
            checks += 1
        for packet in (item.frames[0][:-1], item.frames[0][:-1] + bytes([item.frames[0][-1] ^ 1])):
            rejected(api(exe, batch(temp / "sanitize-bad", [packet]), item.info, "s16", pcm), pcm)
            checks += 1
    for item in partition_fixtures:
        assert observed(api(exe, item.batch, item.info, "s16", pcm))[1:3] == (8, 32768)
        assert pcm.read_bytes() == item.pcm
    precision = precision_matrix({"instrumented": exe}, temp, depths=(4, 16, 24, 32), channel_counts=(1, 2, 8))
    stream, _ = authored(32, 8, 7, DEPTH_CODE[32])
    wide_info = temp / "sanitize-wide.info"
    wide_info.write_bytes(stream[8:42])
    wide_bad = batch(temp / "sanitize-wide.bad", [stream[42:-1] + bytes([stream[-1] ^ 1])])
    for fmt, planes in (("s32", 1), ("s32p", 8)):
        err = rejected(api(exe, wide_bad, wide_info, fmt, pcm, VIVE_FLAC_CHECK_UNTOUCHED="1"), pcm)
        assert err.count("untouched plane") == planes
    return {"instrumented": ["registered FFmpeg flacdec.o", "checked flac_frame.o", "AVCodec client"],
            "sanitizers": ["address", "undefined"], "layout_cases": checks - 2 * len(fixtures),
            "corrupt_packet_cases": 2 * len(fixtures), "partition_boundary_cases": len(partition_fixtures),
            "precision": precision, "wide_crc_untouched": ["s32", "s32p"]}


def fate(root, samples):
    targets = FATE if samples else FATE[:3]
    records = {}
    for mode in ("stock", "vive"):
        build = root / mode
        cmd = ["make", "-j4"]
        if samples:
            cmd.append("SAMPLES=" + str(samples.resolve()))
        run(*cmd, *targets, cwd=build, env=os.environ | {"GIT_CEILING_DIRECTORIES": str(root)})
        for target in targets:
            name = target.removeprefix("fate-")
            receipt = (build / "tests/data/fate" / (name + ".rep")).read_text()
            assert receipt.split(":")[:2] == [name, "0"], receipt
        records[mode] = list(targets)
    return records


def profile(clients, fixtures, pairs, work):
    rng = random.Random(20261026)
    rows, summary = [], []
    for pair in range(pairs):
        order = list(enumerate(fixtures))
        rng.shuffle(order)
        for index, item in order:
            modes = ("stock", "vive") if (pair + index) % 2 == 0 else ("vive", "stock")
            cycles = max(1, work // (item.block * len(item.frames)))
            samples = {}
            receipts = {}
            for name in modes:
                elapsed, frames, per_channel, digest = observed(
                    api(clients[name], item.batch, item.info, "s16", "-", cycles=cycles))
                samples[name] = elapsed
                receipts[name] = [frames, per_channel, digest]
            assert receipts["stock"] == receipts["vive"] and receipts["stock"][0:2] == [
                cycles * len(item.frames), cycles * len(item.frames) * item.block]
            rows.append(dict(pair=pair, channels=item.channels, frame_samples=item.block,
                             order=list(modes), nanoseconds=samples, cycles=cycles,
                             receipt=receipts["stock"]))
    for item in fixtures:
        selected = [r["nanoseconds"] for r in rows
                    if (r["channels"], r["frame_samples"]) == (item.channels, item.block)]
        ratios = [r["vive"] / r["stock"] for r in selected]
        q1, _, q3 = statistics.quantiles(ratios, method="inclusive")
        summary.append(dict(channels=item.channels, frame_samples=item.block,
                            stock_median_ms=statistics.median(r["stock"] for r in selected) / 1e6,
                            vive_median_ms=statistics.median(r["vive"] for r in selected) / 1e6,
                            median_paired_ratio=statistics.median(ratios), q25=q1, q75=q3))
    return dict(clock="CLOCK_MONOTONIC", seed=20261026, pairs=pairs,
                samples_per_channel_per_observation=work, output_format="S16",
                summary=summary, observations=rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--vive-root", type=Path, default=REPO, help="same source checkout used by flac_build.py")
    p.add_argument("--source-label", help="source revision or reproduction description for these specific binaries")
    p.add_argument("--samples", type=Path, help="official FATE tree containing audio-reference/")
    p.add_argument("--profile", action="store_true")
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--pairs", type=int, default=12)
    p.add_argument("--work", type=int, default=1_048_576, help="target samples per channel per observation")
    p.add_argument("--report", type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = p.parse_args()
    root = args.out.resolve()
    records = fate(root, args.samples)
    versions, configurations = {}, {}
    for name in ("stock", "vive"):
        version = subprocess.check_output([root / name / "ffmpeg", "-version"], text=True).splitlines()
        assert version[0].startswith(f"ffmpeg version {RELEASE} ")
        versions[name] = version[0]
        configurations[name] = version[2].removeprefix("configuration: ").replace(
            str(HERE), "$VIVE_ROOT/ports/ffmpeg/upstream").replace(str(root), "$BUILD")
    with tempfile.TemporaryDirectory(prefix="vive-flac-upstream-") as directory:
        temp = Path(directory)
        clients, syms = compile_clients(root, args.cc, temp, args.vive_root.resolve())
        fixtures = [fixture(root / "stock", temp, *case) for case in CASES]
        partition_results, partition_fixtures = partition_boundary(root, clients, temp)
        report = dict(upstream_tag=f"n{RELEASE}", upstream_commit=REVISION, vive_source=args.source_label,
                      versions=versions, configurations=configurations,
                      executable_bytes={name: (root / name / "ffmpeg").stat().st_size for name in versions},
                      compiler=subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                      operating_system=f"{platform.system()} {platform.release()}", machine=platform.machine(),
                      cpu=(subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
                           if platform.system() == "Darwin" else platform.processor()),
                      fate=records, flacdec_object_uses_checked_export=syms,
                      differential=valid_matrix(root, clients, temp, fixtures),
                      precision=precision_matrix({k: clients[k] for k in ("stock", "vive")}, temp, probe=clients["probe"]),
                      widened_routes=precision_routes(root, clients, temp),
                      errors=strict_and_refusal(root, clients, temp),
                      named_outputs=named_results(root, args.cc, temp, fixtures[1]),
                      partition_boundary=partition_results,
                      retained_stock_paths=fallback(clients, temp))
        if args.sanitize:
            report["sanitizers"] = sanitize(root, args.cc, temp, fixtures, args.vive_root.resolve(), partition_fixtures)
        if args.profile:
            report["profile"] = profile(clients, fixtures, args.pairs, args.work)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k:v for k,v in report.items() if k != "profile"}, indent=2))
    if args.profile:
        print(json.dumps(report["profile"]["summary"], indent=2))


if __name__ == "__main__":
    main()
