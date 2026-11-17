"""Exercise FFmpeg n8.1.1's registered FLAC decoder with its normal and checked backends."""
import argparse
import ctypes as C
from dataclasses import dataclass
import json
import os
from pathlib import Path
import platform
import random
import re
import shlex
import statistics
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from flac_build import OUT, REGISTERED, REPO
from flac_predict_check import check as check_predictors, check_rice_escapes, pack, stream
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
# libavcodec/defs.h. EXPLODE changes the response to a reported frame CRC error.
CRCCHECK, EXPLODE, COMPLIANT = 1, 1 << 3, 1 << 17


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
                       root / "link/flac_decode_body.c"],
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
            imports = {line.split()[-1].lstrip("_") for line in undefined.splitlines() if line.split()}
            syms[name] = sorted(symbol for symbol in imports if symbol.startswith("vive_"))
            assert syms[name] == (sorted("vive_" + root for root in REGISTERED) if name == "vive" else [])
        clients[name] = temp / ("api-" + name)
        compile_args = [cc, "-std=c11", "-O3", "-I", build, "-I", (build / "src").resolve()]
        libraries = [build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a", "-L" + str(root / "link")]
        for lib in ("avcodec", "avutil"):
            for token in shlex.split(config["EXTRALIBS-" + lib]):
                if name in obj and token == "-lvive_flac":
                    libraries.append(obj[name])
                libraries.append(token)
        if name == "stock":
            clients["wire"] = temp / "wire"
            run(*compile_args, "-I", root / "link/include", HERE / "flac_decode_header_check.c",
                root / "link/libvive_flac.a", *libraries, "-o", clients["wire"])
            compile_args.append("-DSTOCK_PADDING=1")
        run(*compile_args, HERE / "flac_api.c", *libraries, "-o", clients[name])
    link = link_line(root / "vive")
    assert link.count("-lvive_flac") == 1
    link.insert(link.index("-lvive_flac"), str(obj["probe"]))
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
    # The standalone frame export keeps strict RFC checks and transactional
    # result pointers while AVCodec applies its configured error policy.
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


def plane_layouts(root, cc, temp):
    library = temp / "flac-planes.so"
    run(cc, "-shared", root / "link/flac_output_plane.o", "-o", library)
    write = C.CDLL(str(library)).vive_flac_output_plane
    write.argtypes = [C.c_void_p, C.c_size_t, C.c_void_p, C.c_size_t, *([C.c_uint64] * 6)]
    write.restype = C.c_bool
    channels = 3
    count = 0
    for source_width, width in ((2, 2), (2, 4), (4, 4)):
        sign = 1 << (8 * source_width - 1)
        samples = [-sign, 0x1234, -19, sign - 1, -1, 0x81]
        source = b"".join(x.to_bytes(source_width, "little", signed=True) for x in samples)
        for byteorder in ("little", "big"):
            for plane in (None, *range(channels)):
                lanes = samples if plane is None else samples[plane::channels]
                expected = b"".join((x << (8 * (width - source_width))).to_bytes(width, byteorder, signed=True)
                                    for x in lanes)
                output = C.create_string_buffer(b"\xa5" * (len(expected) + 8))
                assert write(source, len(source), output, len(expected) + 8, channels, plane or 0,
                             plane is not None, source_width, width, byteorder == "big")
                assert output.raw[:-1] == expected + b"\xa5" * 8
                count += 1
    return dict(cases=count, source_and_target_bytes=[[2, 2], [2, 4], [4, 4]],
                orders=["little", "big"], channels=channels)


def packing_routes(clients, temp):
    """Compare narrowing of out-of-precision samples under actual FFmpeg CPU dispatch."""
    count = 17
    cases = []
    for mode, planes, decoded in ((8, [[32767], [-1]], [32767, 32768]),
                                  (9, [[-1], [-32768]], [-32769, -32768]),
                                  (10, [[32767], [1]], [32768, 32767])):
        cases.append((mode, 16, raw_frame(mode, count, planes)[0], decoded))
    for channels in (1, 2, 3, 4, 6, 8):
        # Zero-order prediction with escaped residuals carries a sample above
        # or below int16. Twelve-bit input makes clipping before shifting observable.
        bps = 12
        value = -32769 if channels == 6 else 32768
        header = bytes([255, 248, 0x60, (channels - 1) << 4, 0, count - 1])
        fields = [(16, 8), (0, 6), (15, 4), (17, 5)] + [(value, 17)] * count
        fields += [(0, 8), (0, bps)] * (channels - 1)
        packet = footer(header + bytes([crc(header, 8, 7)]) + pack(fields))
        cases.append((channels - 1, bps, packet, [value] + [0] * (channels - 1)))

    policies = [("native", {}), ("scalar", {"VIVE_FLAC_CPU_FLAGS": "0"})]
    if platform.machine().lower() in ("x86_64", "amd64", "i386", "i686"):
        policies.append(("sse2", {"VIVE_FLAC_CPU_FLAGS": "sse2"}))
    results = {}
    info, out = temp / "packing.info", temp / "packing.pcm"
    for mode, bps, packet, decoded in cases:
        info.write_bytes(stream_for(packet, count, len(decoded), bps=bps)[8:42])
        packets = batch(temp / "packing.frames", [packet])
        for fmt in ("s16", "s16p", "s32", "s32p"):
            bits = 16 if fmt.startswith("s16") else 32
            def pcm(values):
                return b"".join(((v << (bits-bps)) & ((1 << bits)-1)).to_bytes(bits//8, "little")
                                for v in values) * count
            wrapped = pcm(decoded)
            clipped = pcm([max(-32768, min(32767, v)) for v in decoded])
            for name, env in policies:
                outputs = []
                for kind in ("stock", "vive"):
                    result = api(clients[kind], packets, info, fmt, out, **env)
                    assert observed(result)[1:3] == (1, count)
                    outputs.append(out.read_bytes())
                assert outputs[0] == outputs[1], (mode, fmt, name)
                if name == "scalar" or fmt != "s16":
                    assert outputs[0] == wrapped, (mode, fmt, name)
                else:
                    assert outputs[0] in (wrapped, clipped), (mode, fmt, name)
                if fmt == "s16":
                    results.setdefault(name, {})[mode] = "wrap" if outputs[0] == wrapped else "clip"
    return results


def stream_messages(clients, temp):
    raw, _ = raw_frame(0, 16, [[-21]])
    head = bytearray(raw[:6])
    head[2] |= 9
    explicit = footer(bytes(head) + bytes([crc(head, 8, 7)]) + raw[7:-2])
    info = stream_for(raw, 16, 1)[8:42]
    bad_bound = info[:2] + b"\0\3" + info[4:]
    field = (int.from_bytes(info[10:18], "big") & ~(31 << 36)) | (1 << 36)
    bad_depth = info[:10] + field.to_bytes(8, "big") + info[18:]
    cases = (
        ("headerless", None, [explicit], b"Max Blocksize: 65535"),
        ("skipped headers", None, [b"\x7fFLAC\0", b"\x84", explicit], b"skipping vorbis comment"),
        ("two frames in one packet", info, [explicit + explicit], b"underread:"),
        ("extra bare data", info + b"extra", [raw], b"extradata contains -5 bytes too many."),
        ("short bare data", info[:12], [raw], b"extradata NULL or too small."),
        ("short native wrapper", b"fLaC" + bytes(30), [raw], b"extradata too small."),
        ("bad metadata bound", bad_bound, [raw], b"invalid max blocksize: 3"),
        ("bad metadata precision", bad_depth, [raw], b"invalid bps: 2"),
        ("bad inline first block", None, [b"fLaC\x81\0\0\x22" + info], b"invalid header"),
        ("bad inline bound", None, [b"fLaC\x80\0\0\x22" + bad_bound], b"invalid max blocksize: 3"),
    )
    rows = []
    for name, metadata, data, expected in cases:
        source = "-"
        if metadata is not None:
            source = temp / "trace.streaminfo"
            source.write_bytes(metadata)
        packets = batch(temp / "trace.frames", data)
        results = []
        for kind in ("stock", "vive"):
            result = api(clients[kind], packets, source, "s16", temp / "trace.pcm", VIVE_FLAC_TRACE_LOG="1")
            messages = re.findall(rb"^\[flac @ [^]]+\] (.*)", result.stderr, re.MULTILINE)
            results.append((result.returncode, messages))
        assert any(expected in m for m in results[0][1]), (name, results[0])
        assert results[0] == results[1], (name, results)
        rows.append(dict(case=name, messages=[m.decode() for m in results[0][1]]))
    return rows


def packet_error_messages(clients, temp):
    cases = []
    for name, count, fields, diagnostic in (
        ("subframe padding", 16, [(128, 8)], b"invalid subframe padding"),
        ("reserved type", 16, [(4, 8)], b"invalid coding type"),
        ("residual method", 16, [(16, 8), (2, 2), (0, 4)], b"illegal residual coding method 2"),
        ("partition size", 17, [(16, 8), (0, 2), (5, 4)], b"invalid rice order: 5 blocksize 17"),
        ("warmup exceeds partition", 16, [(22, 8), (0, 48), (0, 2), (3, 4)], b"invalid predictor order: 3 > 2"),
        ("coefficient precision", 16, [(64, 8), (0, 16), (15, 4)], b"invalid coeff precision"),
        ("negative shift", 16, [(64, 8), (0, 16), (0, 4), (31, 5)], b"qlevel -1 not supported"),
        ("wasted bits", 16, [(1, 8), (0, 32)], b"Invalid number of wasted bits"),
        ("unterminated Rice", 64, [(16, 8), (0, 10), (0, 64)], b"invalid residual"),
    ):
        source = stream(pack(fields), count, 16)
        cases.append((name, source[8:42], source[42:], 0, diagnostic))
    valid = stream(pack([(0, 8), (1234, 16)]), 16, 16)
    for flags, diagnostic in ((0, b"overread: 1"), (CRCCHECK, b"overread: 1"),
                              (CRCCHECK | EXPLODE, b"CRC error")):
        cases.append((f"short footer flags={flags}", valid[8:42], valid[42:-1], flags, diagnostic))

    rows = []
    for name, metadata, packet, flags, expected in cases:
        info = temp / "error.streaminfo"
        info.write_bytes(metadata)
        packets = batch(temp / "error.frames", [packet])
        messages = []
        for kind in ("stock", "vive"):
            result = api(clients[kind], packets, info, "s16", temp / "errors.pcm", VIVE_FLAC_ERRORS=str(flags))
            assert result.returncode != 0, (name, kind)
            messages.append(re.findall(rb"^\[flac @ [^]]+\] (.*)", result.stderr, re.MULTILINE))
        assert any(expected in line for line in messages[0]), (name, messages[0])
        assert messages[0] == messages[1], (name, messages)
        rows.append(dict(case=name, diagnostics=[text.decode() for text in messages[0]]))
    return rows


def strict_and_refusal(root, clients, temp):
    target = temp / "error.pcm"
    packet, _ = raw_frame(1, 256, [[-3000], [1400]])
    info_bytes = stream_for(packet, 256, 2)[8:42]
    info = temp / "known.streaminfo"
    info.write_bytes(info_bytes)
    original = struct.pack("<hh", -3000, 1400) * 256
    packets = batch(temp / "known.frames", [packet])
    errors = {}
    for layout in ("FC+LFE", "FR+FL"):
        for kind in ("stock", "vive"):
            result = api(clients[kind], packets, info, "s16p", target, VIVE_FLAC_LAYOUT=layout)
            assert observed(result)[1:3] == (1, 256) and target.read_bytes() == original
    errors["preserved_caller_layouts"] = ["FC+LFE", "FR+FL"]
    for mode, message in (("refuse", "Invalid data found"), ("short", "external"),
                          ("zero", "external"), ("over", "external"),
                          ("wide-pcm", "external"), ("wide-consumed", "external")):
        err = rejected(api(clients["probe"], packets, info, "s16", target, VIVE_FLAC_PROBE=mode),
                       target, f"Vive FLAC {mode} ch=2 block=256")
        assert message.lower() in err.lower()
        errors[mode] = "invalid data" if mode == "refuse" else "invalid returned byte count"
    fakefile = temp / "known.flac"
    fakefile.write_bytes(stream_for(packet, 256, 2))
    cli = decode(clients["ffmpeg-probe"], fakefile, env={"VIVE_FLAC_PROBE": "refuse"})
    assert cli.returncode and not cli.stdout and b"Vive FLAC refuse ch=2 block=256" in cli.stderr, cli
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
    # The registered decoder ignores alignment bits even with strict CRC.
    side, padding = raw_frame(8, 17, [[32767], [1]])
    assert padding
    body = bytearray(side[:-2])
    body[-1] |= 1
    actual = batch(temp / "nonzero_alignment", [footer(body)])
    for kind in ("stock", "vive"):
        result = api(clients[kind], actual, info, "s16", target, VIVE_FLAC_ERRORS=str(CRCCHECK | EXPLODE))
        assert observed(result)[1:3] == (1, 17) and target.read_bytes() == struct.pack("<hh", 32767, 32766) * 17
    errors["nonzero_alignment"] = [32767, 32766]
    errors["out_of_precision_packing"] = packing_routes(clients, temp)
    capped = temp / "narrow.streaminfo"
    capped.write_bytes(bytes.fromhex("00100080") + info_bytes[4:])
    for kind in ("stock", "vive"):
        rejected(api(clients[kind], packets, capped, "s16", target), target)
    errors["over_stream_maximum"] = "both reject a 256-sample frame with maxBlock 128"
    for action, bad in [("crc8", packet[:6] + bytes([packet[6] ^ 1]) + packet[7:]),
                        ("truncated", packet[:-4])]:
        subset = batch(temp / ("bad-" + action), [bad])
        for kind in ("stock", "vive"):
            rejected(api(clients[kind], subset, info, "s16", target), target)
        errors[action] = "both reject"
    subset = batch(temp / "bad-frame-crc", [packet[:-1] + bytes([packet[-1] ^ 1])])
    errors["crc16"] = {}
    for mode, flags in (("default", 0), ("explode", EXPLODE), ("check", CRCCHECK),
                        ("compliant", COMPLIANT), ("check-explode", CRCCHECK | EXPLODE),
                        ("compliant-explode", COMPLIANT | EXPLODE)):
        reports_crc = bool(flags & (CRCCHECK | COMPLIANT))
        rejects = reports_crc and bool(flags & EXPLODE)
        for kind in ("stock", "vive"):
            result = api(clients[kind], subset, info, "s16", target, VIVE_FLAC_ERRORS=str(flags))
            assert (b"CRC error" in result.stderr) == reports_crc, (kind, mode, result.stderr)
            if rejects:
                rejected(result, target)
            else:
                assert observed(result)[1:3] == (1, 256) and target.read_bytes() == original
        errors["crc16"][mode] = "rejected" if rejects else "warned and decoded" if reports_crc else "decoded"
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


def packet_routes(clients, temp):
    results = []
    target = temp / "packet.pcm"
    def check(label, frames, info, fmt, expected, **env):
        args = (frames, info, fmt, target)
        for kind in ("stock", "vive"):
            observed(api(clients[kind], *args, **env))
            assert target.read_bytes() == expected, (kind, label)
        rejected(api(clients["probe"], *args, VIVE_FLAC_PROBE="refuse", **env),
                 target, "Vive FLAC refuse")
        results.append(label)
    def with_rate(frame, code):
        head = bytearray(frame[:6])
        head[2] |= code
        return footer(bytes(head) + bytes([crc(head, 8, 7)]) + frame[7:-2])

    mono, _ = raw_frame(0, 128, [[-37]])
    raw = with_rate(mono, 9)  # Headerless streams need an explicit initial rate.
    packets = batch(temp / "native.frames", [raw, raw])
    expected = struct.pack("<h", -37) * 256
    check("missing STREAMINFO, two explicit frames", packets, "-", "s16", expected)
    info = temp / "native.streaminfo"
    info.write_bytes(stream_for(raw, 128, 1)[8:42])
    check("upstream legacy LPC option", packets, info, "s16", expected, VIVE_FLAC_OLD_LPC="1")
    info.write_bytes(b"\0\0" + info.read_bytes()[2:])
    check("STREAMINFO with zero minimum block size", packets, info, "s16", expected)
    prelude = b"fLaC\x80\x00\x00\x22" + info.read_bytes()
    info.write_bytes(prelude)
    check("extradata with fLaC marker", packets, info, "s16", expected)
    # The decoder consumes successive packets and returns the unconsumed tail when
    # a complete metadata chain and the first audio frame share a single AVPacket.
    padding = b"\x81\x00\x00\x03pad"
    prelude = prelude[:4] + b"\x00" + prelude[5:] + padding
    events = batch(temp / "packets-and-metadata",
                   [b"\x7fFLAC\x01", b"\x84comment", b"short", prelude + raw, raw])
    check("Ogg marker, comments, short packet and coalesced metadata", events, "-", "s16p", expected)
    bad_events = {
        "truncated inline metadata block": prelude[:-2],
        "wrong first metadata type": b"fLaC\x81" + prelude[5:42],
    }
    for label, malformed in bad_events.items():
        frames = batch(temp / "malformed-metadata", [malformed])
        for kind in ("stock", "vive"):
            rejected(api(clients[kind], frames, "-", "s16", target), target)
        results.append(label)
    # Raw/wrapped extradata always points at STREAMINFO. In a later inline
    # header the decoder already knows the stream parameters and skips blocks.
    untyped_header = bad_events["wrong first metadata type"]
    info.write_bytes(untyped_header)
    check("wrapped extradata uses its fixed STREAMINFO offset", packets, info, "s16", expected)
    check("later metadata blocks retain the initial stream parameters",
          batch(temp / "later-metadata", [untyped_header + raw, raw]), info, "s16", expected)
    check("short complete metadata before an explicit frame",
          batch(temp / "short-metadata", [b"fLaC" + padding, raw, raw]), "-", "s16", expected)
    stereo, _ = raw_frame(1, 128, [[-8], [27]])
    frames = batch(temp / "channel-and-rate-change", [raw, mono, with_rate(stereo, 10)])
    trace = [b"frame 128 1 44100 s16p 4", b"frame 128 1 44100 s16p 4",
             b"frame 128 2 48000 s16p 3"]
    pcm = expected + struct.pack("<hh", -8, 27) * 128
    for kind in ("stock", "vive"):
        result = api(clients[kind], frames, "-", "s16p", target, VIVE_FLAC_TRACE_FRAMES="1")
        assert observed(result)[1:3] == (3, 384) and target.read_bytes() == pcm
        assert [s for s in result.stderr.splitlines() if s.startswith(b"frame ")] == trace
        rejected(api(clients[kind], batch(temp / "missing-rate", [mono]), "-", "s16", target), target)
    results.extend(("inherited rate followed by new rate and layout", "missing initial rate"))
    eight, _ = raw_frame(0, 128, [[-7]], bps=8, depth_code=1)
    frames = batch(temp / "depth-change", [raw, with_rate(eight, 9)])
    for kind in ("stock", "vive"):
        result = api(clients[kind], frames, "-", "s16", target)
        assert result.returncode == 23 and b"published 1 frames" in result.stderr
        assert target.read_bytes() == expected[:256]
    results.append("depth change preserves only the preceding frame")
    for label, extra in (("short raw extradata", prelude[8:41]),
                         ("incomplete wrapped extradata", prelude[:41])):
        info.write_bytes(extra)
        for kind in ("stock", "vive"):
            rejected(api(clients[kind], packets, info, "s16", target), target)
        results.append(label)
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
                marker = f"Vive FLAC refuse ch={channels} block=18 bps={depth}"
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
        marker = f"Vive FLAC refuse ch={channels} block=512 bps={depth}"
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
    for fmt in ("s32", "s32p"):
        # Both the body and the footer policy operate on private scratch. A
        # refusal precedes get_buffer2 and never publishes a destination.
        untouched = {"VIVE_FLAC_CHECK_UNTOUCHED": "1"}
        for mode in modes:
            marker = f"Vive FLAC {mode} ch=8 block=18 bps=32"
            err = rejected(api(clients["probe"], packets, info, fmt, target, VIVE_FLAC_PROBE=mode, **untouched),
                           target, marker)
            assert err.count(marker) == 1 and "untouched plane" not in err
            assert ("invalid data" if mode == "refuse" else "external") in err.lower()
        for kind in ("stock", "vive"):
            err = rejected(api(clients[kind], corrupt, info, fmt, target,
                               VIVE_FLAC_ERRORS=str(CRCCHECK | EXPLODE), **untouched),
                           target, "CRC error")
            assert "untouched plane" not in err
        err = rejected(api(clients["probe"], packets, info, fmt, target, VIVE_FLAC_DENY_HOST="1",
                           VIVE_FLAC_PROBE="pass"), target, "Cannot allocate memory")
        assert "Vive FLAC pass" in err and "host allocation denied" in err
        success_result = api(clients["allocation"], packets, info, fmt, target)
        assert observed(success_result)[1:3] == (1, 18) and target.read_bytes() == sample_bytes(planes, 32, 4)
        assert success_result.stderr.count(b"owner acquired") == success_result.stderr.count(b"owner released") == 2
        for ordinal in (1, 2):
            err = rejected(api(clients["allocation"], packets, info, fmt, target, VIVE_FLAC_DENY_OWNER=str(ordinal),
                               **untouched), target, "owner denied")
            assert "untouched plane" not in err
            assert err.count("owner acquired") == err.count("owner released") == ordinal - 1
    return dict(stock_encodes=encodes, short_surround_samples=1, refusal_bits=32, refusal_channels=8,
                forced_results=list(modes), calls_per_result=1, checked_owner_denials=[1, 2],
                host_denial_after_callback=True, crc_rejected_before_frame_allocation=True)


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
    # Instrument every checked export imported by the registered decoder.
    checked = []
    for name in REGISTERED:
        obj = temp / ("sanitize-" + name + ".o")
        run(cc, "-O2", "-g", "-std=c11", *flags, "-I", vive_root / "core/runtime",
            "-include", root / "link/include/flac_vive.h",
            "-c", root / "link" / (name + ".c"), "-o", obj)
        checked.append(str(obj))
    original = link_line(build)
    cmd = [token for token in original if not (token.startswith("fftools/") and token.endswith(".o"))]
    exe = temp / "sanitize-api"
    main = temp / "sanitize-main.o"
    run(cc, "-std=c11", "-O2", *flags, "-I", build, "-I", (build / "src").resolve(),
        "-c", HERE / "flac_api.c", "-o", main)
    pos = cmd.index("ffmpeg_g")
    cmd[pos:pos+1] = [str(exe), str(main), str(decoder)]
    pos = cmd.index("-lvive_flac")
    cmd[pos:pos+1] = checked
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
            rejected(api(exe, batch(temp / "sanitize-bad", [packet]), item.info, "s16", pcm,
                         VIVE_FLAC_ERRORS=str(CRCCHECK | EXPLODE)), pcm)
            checks += 1
    for item in partition_fixtures:
        assert observed(api(exe, item.batch, item.info, "s16", pcm))[1:3] == (8, 32768)
        assert pcm.read_bytes() == item.pcm
    precision = precision_matrix({"instrumented": exe}, temp, depths=(4, 16, 24, 32), channel_counts=(1, 2, 8))
    stream, _ = authored(32, 8, 7, DEPTH_CODE[32])
    wide_info = temp / "sanitize-wide.info"
    wide_info.write_bytes(stream[8:42])
    wide_bad = batch(temp / "sanitize-wide.bad", [stream[42:-1] + bytes([stream[-1] ^ 1])])
    for fmt in ("s32", "s32p"):
        err = rejected(api(exe, wide_bad, wide_info, fmt, pcm, VIVE_FLAC_CHECK_UNTOUCHED="1",
                           VIVE_FLAC_ERRORS=str(CRCCHECK | EXPLODE)), pcm)
        assert "untouched plane" not in err
    return {"instrumented": ["registered FFmpeg flacdec.o", *[Path(x).name for x in checked], "AVCodec client"],
            "sanitizers": ["address", "undefined"], "layout_cases": checks - 2 * len(fixtures),
            "corrupt_packet_cases": 2 * len(fixtures), "partition_boundary_cases": len(partition_fixtures),
            "precision": precision, "wide_crc_refused_before_allocation": ["s32", "s32p"]}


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
                      fate=records, flacdec_imports=syms,
                      wire=run(clients["wire"], capture_output=True, text=True).stdout.strip(),
                      differential=valid_matrix(root, clients, temp, fixtures),
                      precision=precision_matrix({k: clients[k] for k in ("stock", "vive")}, temp, probe=clients["probe"]),
                      widened_routes=precision_routes(root, clients, temp),
                      errors=strict_and_refusal(root, clients, temp),
                      diagnostic_packets=packet_error_messages(clients, temp),
                      stream_messages=stream_messages(clients, temp),
                      named_outputs=named_results(root, args.cc, temp, fixtures[1]),
                      output_planes=plane_layouts(root, args.cc, temp),
                      partition_boundary=partition_results,
                      predictors=check_predictors(root / "stock/ffmpeg", root / "vive/ffmpeg"),
                      rice_escapes=check_rice_escapes(root / "stock/ffmpeg", root / "vive/ffmpeg"),
                      packet_routes=packet_routes(clients, temp))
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
