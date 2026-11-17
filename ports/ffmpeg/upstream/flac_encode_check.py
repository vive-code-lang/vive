"""Compare the pinned registered FLAC encoders, their metadata, and independent PCM decoders."""
import argparse
import ctypes as C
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
from flac_encode_build import OUT, REGISTERED_ROOTS, REPO
from flac_upstream_check import api as decode_api, batch, fate, observed, RELEASE, REVISION
from qoi_upstream_check import link_line
from flac_encode_precision_check import signal
from flac_precision_check import sample_bytes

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


def packet_api(exe, raw, ch, rate, block, cycles, target, bits=16, **env):
    if target == "-" and not env:
        env["VIVE_FLAC_ENCODE_PROFILE"] = "1"
    return subprocess.run([exe, raw, str(ch), str(rate), str(block), str(cycles), target, str(bits)],
                          env=os.environ | env, capture_output=True)


def clients(root, temp, cc):
    executables, symbols = {}, {}
    probe = temp / "refusal.o"
    run([cc, "-std=c11", "-O2", "-I", root / "link/include", "-c", HERE / "flac_encode_refusal.c", "-o", probe])
    for name in ("stock", "vive", "probe"):
        base = root / ("stock" if name == "stock" else "vive")
        if name != "probe":
            def roots(path, flag):
                output = subprocess.check_output(["nm", flag, path], text=True)
                return {line.split()[-1].lstrip("_") for line in output.splitlines() if "vive_flac_" in line}
            imports = roots(base / "libavcodec/flacenc.o", "-u")
            actual = roots(base / "ffmpeg_g", "-g")
            registered = {"vive_" + entry for entry in REGISTERED_ROOTS}
            expected = registered if name == "vive" else set()
            assert imports == expected, (name, imports ^ expected)
            assert actual & registered == expected, (name, (actual & registered) ^ expected)
            symbols[name] = sorted(imports)
        config = dict(row.split("=", 1) for row in (base / "ffbuild/config.mak").read_text().splitlines()
                      if "=" in row and not row.startswith("#"))
        cmd = [cc, "-std=c11", "-O3", "-I", base, "-I", (base / "src").resolve(),
               HERE / "flac_encode_api.c", base / "libavcodec/libavcodec.a", base / "libavutil/libavutil.a",
               "-L" + str(root / "link")]
        for lib in ("avcodec", "avutil"):
            for token in shlex.split(config["EXTRALIBS-" + lib]):
                if name == "probe" and token == "-lvive_flac_encode":
                    cmd.append(probe)
                cmd.append(token)
        executables[name] = temp / ("api-" + name)
        run([*cmd, "-o", executables[name]])
        if name == "stock":
            decoder = [HERE / "flac_api.c" if arg == HERE / "flac_encode_api.c" else arg for arg in cmd]
            executables["stock-decoder"] = temp / "api-stock-decoder"
            run([*decoder, "-DSTOCK_PADDING=1", "-o", executables["stock-decoder"]])
    cmd = link_line(root / "vive")
    assert cmd.count("-lvive_flac_encode") == 1
    cmd.insert(cmd.index("-lvive_flac_encode"), str(probe))
    executables["ffmpeg-probe"] = temp / "ffmpeg-probe"
    cmd[cmd.index("ffmpeg_g")] = str(executables["ffmpeg-probe"])
    run(cmd, cwd=root / "vive")
    return executables, symbols


def encode(exe, pcm, ch, rate, block, path=None, bits=16, options=(), **extra_env):
    dst = path if path else "pipe:1"
    layouts = ("mono", "stereo", "3.0", "quad", "5.0(side)", "5.1(side)", "6.1", "7.1")
    args = [exe, "-nostdin", "-v", "error", "-xerror", "-y", "-f", f"s{bits}le", "-ar", str(rate),
            "-ch_layout", layouts[ch-1], "-i", "pipe:0", "-c:a", "flac",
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


def compare_streams(stock, checked, case):
    if stock == checked:
        return
    end = min(len(stock), len(checked))
    at = next((i for i in range(end) if stock[i] != checked[i]), end)
    raise AssertionError(f"{case}: first difference at byte {at}, "
                         f"stock {stock[at:at+8].hex()} ({len(stock)} bytes), "
                         f"checked {checked[at:at+8].hex()} ({len(checked)} bytes)")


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
        encodings = {}
        for name in ("stock", "vive"):
            ff = root / name / "ffmpeg"
            path = temp / f"{name}-{ch}-{block}-{shape}.flac"
            succeeded(encode(ff, pcm, ch, rate, block, path))
            stream = path.read_bytes()
            seekable = stream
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
            public = out.read_bytes()
            assert streaminfo(public) == info
            independent(public, pcm, ch, rate)
            stream = succeeded(encode(ff, pcm, ch, rate, block))
            live = streaminfo(stream)
            assert live["samples"] == 0 and live["md5"] == "00"*16
            assert stock_decode(stock / "ffmpeg", stream) == pcm
            independent(stream, pcm, ch, rate)
            encodings[name] = (seekable, public, stream)
        for label, baseline, actual in zip(("file", "avcodec", "pipe"), encodings["stock"], encodings["vive"]):
            compare_streams(baseline, actual, (shape, ch, block, label))
        comparisons.append(dict(channels=ch, block_samples=block, samples=total, sample_rate=rate, signal=shape,
                                pcm_bytes=len(pcm), payload_bytes=sizes, stream_min_max_file=info_by_mode,
                                packets=(total + block - 1) // block))
    return comparisons


def refusals(root, apis, temp):
    raw = temp / "refusal.s16le"
    pcm = profile_input(2, 256, "texture")
    raw.write_bytes(pcm)
    errors = {}
    result = packet_api(apis["probe"], raw, 2, 44100, 256, 1, "-")
    assert result.returncode == 23 and b"published 0 packets" in result.stderr, result.stderr
    assert b"Invalid data" in result.stderr and result.stderr.count(b"refused Vive FLAC unpack") == 1
    errors["checked_unpack"] = "INVALIDDATA"
    for name in ("stock", "vive"):
        result = packet_api(apis[name], raw, 2, 44100, 256, 1, "-", VIVE_FLAC_ENCODE_DENY_HOST="1")
        message = result.stderr.decode(errors="replace")
        assert result.returncode == 23 and "published 0 packets" in message and "Cannot allocate memory" in message
    errors["host_packet_allocation"] = "ENOMEM from both AVCodec builds, zero packets issued"
    # The muxer already wrote the fLaC header. The failed encoder must add no audio frame.
    cli = encode(apis["ffmpeg-probe"], pcm, 2, 44100, 256)
    assert cli.returncode and b"refused Vive FLAC unpack" in cli.stderr
    records = temp / "refusing.flac"; records.write_bytes(cli.stdout)
    assert not packet_sizes(root / "stock", records)
    return errors


def selected_paths(root, apis, temp, samples):
    empty, seekable = [], []
    for mode in ("stock", "vive"):
        ff = root / mode / "ffmpeg"
        file = temp / ("empty-" + mode + ".flac")
        succeeded(encode(ff, b"", 1, 44100, 256, file))
        assert not packet_sizes(root / "stock", file)
        seekable.append(file.read_bytes())
        empty.append(succeeded(encode(ff, b"", 1, 44100, 256)))
    compare_streams(*seekable, "empty file")
    compare_streams(*empty, "empty pipe")
    selected = {"empty_pipe_bytes":len(empty[0]), "empty_file_audio_packets":0}
    if samples:
        path = samples / "audio-reference/chorusnoise_2ch_44kHz_s16.wav"
        # fate-flac-rice-params uses the default encoder options on this file.
        result = subprocess.run([apis["ffmpeg-probe"], "-nostdin", "-v","error","-xerror",
                                 "-i", path, "-c:a","flac","-flags","+bitexact","-f","flac","pipe:1"],
                                capture_output=True)
        assert result.returncode and b"refused Vive FLAC unpack ch=2" in result.stderr, result.stderr
        selected["official_default_sample_reaches_vive"] = path.name
        recordings = [
            ("luckynight_2ch_44kHz_s16.wav", ("-compression_level", "12")),
            ("divertimenti_2ch_96kHz_s24.wav", ("-lpc_type", "cholesky")),
            ("drums_2ch_44kHz_s32_wastedbits.wav", ("-strict", "experimental")),
        ]
        for filename, options in recordings:
            command = ["-nostdin", "-v", "error", "-xerror", "-i", samples / "audio-reference" / filename,
                       "-c:a", "flac", "-frame_size", "1024", "-frames:a", "4", "-flags", "+bitexact",
                       *options, "-f", "flac", "pipe:1"]
            stock, actual = (subprocess.check_output([root / name / "ffmpeg", *command])
                             for name in ("stock", "vive"))
            compare_streams(stock, actual, (filename, options))
        selected["official_recordings_compared"] = [name for name, _ in recordings]
    return selected


def explicit_profiles(root, apis):
    rows = []
    profiles = [(2, 16, ("-compression_level", str(level))) for level in range(13)]
    profiles.extend((2, 16, ("-prediction_order_method", method))
                    for method in ("estimation", "2level", "4level", "8level", "search", "log"))
    profiles.extend((2, 16, ("-lpc_type", predictor)) for predictor in ("none", "fixed", "levinson"))
    profiles.extend([
        (2, 16, ("-lpc_type", "cholesky", "-lpc_passes", "3")),
        (2, 16, ("-exact_rice_parameters", "1")),
        (2, 16, ("-min_partition_order", "1", "-max_partition_order", "3")),
        (2, 24, ("-min_prediction_order", "2", "-max_prediction_order", "6")),
        (2, 16, ("-lpc_coeff_precision", "13")),
        (2, 16, ("-multi_dim_quant", "1")),
        (3, 16, ("-compression_level", "5")),
        (2, 24, ("-ch_mode", "left_side", "-lpc_type", "fixed")),
    ])
    for ch, bits, options in profiles:
        pcm = profile_input(ch, 517, "texture", bits)
        params = dict(ch=ch, rate=44100, block=256, bits=bits, options=options)
        baseline = succeeded(encode(root / "stock/ffmpeg", pcm, **params))
        compare_streams(baseline, succeeded(encode(root / "vive/ffmpeg", pcm, **params)), options)
        probe = encode(apis["ffmpeg-probe"], pcm, **params)
        assert probe.returncode and b"refused Vive FLAC unpack" in probe.stderr, (options, probe.stderr)
        assert stock_decode(root / "stock/ffmpeg", baseline, bits) == pcm
        rows.append(dict(channels=ch, bits=bits, options=list(options)))
    return rows


def wide_case(root, apis, temp, depth, ch, block, total, mode, xiph):
    planes = signal(depth, ch, "noise", total)
    for c, plane in enumerate(planes):
        rails = [-(1 << (depth - 1)), (1 << (depth - 1)) - 1]
        plane[:2] = rails[::-1] if c % 2 else rails
    pcm = sample_bytes(planes, depth, depth // 8)
    raw = temp / "wide-input.raw"
    raw.write_bytes(pcm)
    modes = {"indep": 1, "left_side": 8, "right_side": 9, "mid_side": 10}
    env = {"VIVE_FLAC_ENCODE_ASSIGNMENT": mode} if mode else {}
    options = (["-strict", "experimental"] if depth == 32 else []) + (["-ch_mode", mode] if mode else [])
    assignments, probed, encodings = {}, {}, {}
    for name in ("stock", "vive"):
        output = temp / f"wide-{name}.flac"
        result = packet_api(apis[name], raw, ch, 44100, block, 1, output, depth, VIVE_FLAC_ENCODE_TRACE="1", **env)
        count, samples, payload = map(int, succeeded(result).split()[2:5])
        info = streaminfo(output.read_bytes())
        assert (info["bits"], info["channels"], info["rate"], info["samples"]) == (depth, ch, 44100, total)
        assert info["md5"] == hashlib.md5(pcm).hexdigest() and samples == total
        trace = [tuple(map(int, line.split()[1:])) for line in result.stderr.splitlines() if line.startswith(b"packet ")]
        pts, duration, sizes = zip(*trace)
        assert len(sizes) == count and (min(sizes), max(sizes), sum(sizes)) == (info["min_bytes"], info["max_bytes"], payload)
        assert list(pts) == list(range(123, 123 + total, block))
        assert list(duration) == [min(block, total-i) for i in range(0, total, block)]
        stream = output.read_bytes()
        frames = []
        pos = 42
        for size in sizes:
            frames.append(stream[pos:pos+size])
            pos += size
        assert pos == len(stream)
        info_file = temp / "wide.streaminfo"
        info_file.write_bytes(stream[8:42])
        decoded = temp / "wide.decoded"
        decoded_format = "s16" if depth == 16 else "s32"
        replay = decode_api(apis["stock-decoder"], batch(temp / "wide.batch", frames), info_file,
                            decoded_format, decoded, VIVE_FLAC_STRICT="1")
        assert observed(replay)[1:3] == (count, total)
        assert decoded.read_bytes() == sample_bytes(planes, depth, 2 if depth == 16 else 4)
        packets = json.loads(subprocess.check_output([root / "stock/ffprobe", "-v", "error", "-show_packets",
                             "-show_entries", "packet=pos,size,pts,duration", "-of", "json", output]))["packets"]
        probed[name] = len(packets)
        # n8.1.1's native FLAC parser may discard very large noise frames. The
        # encoder's public packet boundaries above also exercise the stock decoder directly.
        if packets or block < 65535:
            assert [int(p["size"]) for p in packets] == list(sizes)
            assert [int(p["pts"]) for p in packets] == [x-123 for x in pts]
            assert [int(p["duration"]) for p in packets] == list(duration)
            assert stock_decode(root / "stock/ffmpeg", stream, depth) == pcm
        assignments[name] = [frame[3] >> 4 for frame in frames]
        if ch != 2 or mode:
            assert assignments[name] == [ch-1 if ch != 2 else modes[mode]] * count
        live = succeeded(encode(root / name / "ffmpeg", pcm, ch, 44100, block, bits=depth, options=options))
        assert streaminfo(live)["samples"] == 0
        if packets:
            assert stock_decode(root / "stock/ffmpeg", live, depth) == pcm
        encodings[name] = (stream, live)
        if xiph:
            for data in (stream, live):
                assert subprocess.check_output([xiph, "--totally-silent", "-d", "-c", "--force-raw-format",
                                                "--endian=little", "--sign=signed", "-"], input=data) == pcm
    for label, baseline, actual in zip(("avcodec", "pipe"), encodings["stock"], encodings["vive"]):
        compare_streams(baseline, actual, (depth, ch, block, mode, label))
    if "probe" in apis:
        result = packet_api(apis["probe"], raw, ch, 44100, block, 1, "-", depth, **env)
        marker = f"refused Vive FLAC unpack ch={ch} plane=0 samples={min(block, total)} bits={depth}"
        assert result.returncode == 23 and result.stderr.count(marker.encode()) == 1
        assert b"published 0 packets" in result.stderr
    return dict(bits=depth, channels=ch, block=block, samples=total, mode=mode or "auto", assignments=assignments,
                packets=count, stock_native_probe_packets=probed, xiph=bool(xiph))


def wide_shapes(root, apis, temp, xiph):
    cases = [(b, c, 32, 65, None) for b in (16, 24, 32) for c in range(1, 9)]
    cases += [(b, 2, 32, 65, m) for b in (16, 24, 32) for m in ("indep", "left_side", "right_side", "mid_side")]
    cases += [(24, 6, 32, 65, "right_side"), (32, 8, 65535, 65536, None), (32, 2, 65535, 65536, "mid_side")]
    return [wide_case(root, apis, temp, *case, xiph) for case in cases]


def negotiated_depths(root):
    rows = []
    for wire, request, experimental, expected in ((16, 8, False, 16), (32, 24, False, 24),
                                                   (32, 32, False, 24), (32, 32, True, 32)):
        planes = signal(wire, 2, "noise", 33)
        pcm = sample_bytes(planes, wire, wire // 8)
        shift = wire - expected
        trimmed = [[(x >> shift) << shift for x in ch] for ch in planes]
        options = ["-bits_per_raw_sample", str(request)] + (["-strict", "experimental"] if experimental else [])
        encodings = {}
        for name in ("stock", "vive"):
            stream = succeeded(encode(root / name / "ffmpeg", pcm, 2, 44100, 32, bits=wire, options=options))
            encodings[name] = stream
            assert streaminfo(stream)["bits"] == expected
            assert stock_decode(root / "stock/ffmpeg", stream, wire) == sample_bytes(trimmed, wire, wire // 8)
        compare_streams(encodings["stock"], encodings["vive"], (wire, request, experimental))
        rows.append(dict(input_bits=wire, requested_bits=request, experimental=experimental, encoded_bits=expected))
    return rows


def digest_inputs(root, cc, temp):
    lib = temp / "digest.so"
    run([cc, "-shared", root / "link/flac_enc_digest.o", "-o", lib])
    digest = C.CDLL(str(lib)).vive_flac_enc_digest
    word = C.c_uint64
    digest.argtypes = [C.c_void_p, C.c_size_t, C.c_void_p, C.c_size_t, word, word,
                       C.POINTER(word), C.POINTER(word), C.POINTER(word)]
    digest.restype = C.c_bool
    rows = []
    for bits in (16, 24, 32):
        samples = [-(1 << (bits - 1)), (1 << (bits - 1)) - 1, -2, 1, 0]
        expected = b"".join(v.to_bytes(bits // 8, "little", signed=True) for v in samples)
        size = len(expected)
        for order in ("little", "big"):
            big = order == "big"
            native = b"".join(((v << 8) | 0x5b).to_bytes(4, order, signed=True)
                              if bits == 24 else v.to_bytes(bits // 8, order, signed=True) for v in samples)
            for capacity in (0, size - 1, size):
                scratch = (C.c_ubyte * (size + 2))(*([0xa5] * (size + 2)))
                reserve, used, copied = word(), word(), word()
                assert digest(native, len(native), C.byref(scratch, 1) if capacity else None,
                              capacity, bits, big, C.byref(reserve), C.byref(used), C.byref(copied))
                if capacity < size and (bits != 16 or big):
                    assert (reserve.value, used.value, copied.value) == (size, 0, 0)
                    assert bytes(scratch) == b"\xa5" * (size + 2)
                elif bits == 24 or big:
                    assert (reserve.value, used.value, copied.value) == (0, size, 1)
                    assert bytes(scratch) == b"\xa5" + expected + b"\xa5"
                else:
                    assert (reserve.value, used.value, copied.value) == (0, size, 0)
                    assert native[:used.value] == expected and bytes(scratch) == b"\xa5" * (size + 2)
            rows.append(dict(bits=bits, native_order=order, digest_bytes=size))
    return rows


def wide_refusals(apis, temp):
    raw = temp / "denial.s24le"
    raw.write_bytes(sample_bytes(signal(24, 8, "noise", 32), 24, 3))
    for fault, expected in (("DENY_HOST", b"Cannot allocate memory"), ("SHORT_FRAME", b"Invalid data")):
        result = packet_api(apis["vive"], raw, 8, 44100, 32, 1, "-", 24,
                            **{"VIVE_FLAC_ENCODE_" + fault: "1"})
        assert result.returncode == 23 and expected in result.stderr and b"published 0 packets" in result.stderr
    short = packet_api(apis["probe"], raw, 8, 44100, 32, 1, "-", 24, VIVE_FLAC_ENCODE_SHORT_FRAME="1")
    assert short.returncode == 23 and b"Invalid data" in short.stderr and b"refused Vive FLAC unpack" not in short.stderr
    return dict(bits=24, channels=8, host_denial=True, short_input_owner=True)


def sanitize(root, cc, temp, vive_root, stock_apis):
    build = root / "vive"
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    make = subprocess.check_output(["make", "-nsW", "src/libavcodec/flacenc.c", "V=1",
                                    "libavcodec/flacenc.o"], cwd=build, text=True)
    cmd, = [shlex.split(line) for line in make.splitlines() if " -o libavcodec/flacenc.o " in line]
    cmd[cmd.index("-MF") + 1] = str(temp / "encode.d")
    codec = temp / "san-codec.o"; cmd[cmd.index("-o") + 1] = str(codec)
    run([*cmd, *flags, "-Dav_fast_malloc=flac_test_scratch_alloc"], cwd=build)
    checked = {}
    for name in REGISTERED_ROOTS:
        obj = temp / ("san-" + name + ".o")
        run([cc, "-O2", "-g", "-std=c11", *flags, "-I", vive_root / "core/runtime",
             "-include", root / "link/include/flac_encode_vive.h", "-c", root / "link" / (name + ".c"), "-o", obj])
        checked[name] = str(obj)
    client = temp / "san-api.o"
    run([cc, "-O2", "-std=c11", *flags, "-I", build, "-I", (build / "src").resolve(),
         "-c", HERE / "flac_encode_api.c", "-o", client])
    original = link_line(build)
    cmd = [v for v in original if not (v.startswith("fftools/") and v.endswith(".o"))]
    exe = temp / "san-api"
    pos = cmd.index("ffmpeg_g")
    cmd[pos:pos+1] = [str(exe), str(client), str(codec)]
    link = cmd.index("-lvive_flac_encode")
    run([*cmd[:link], *checked.values(), *cmd[link+1:], *flags], cwd=build)
    probe_obj, probe = temp / "san-probe.o", temp / "san-probe"
    run([cc, "-std=c11", "-O2", *flags, "-I", root / "link/include",
         "-c", HERE / "flac_encode_refusal.c", "-o", probe_obj])
    cmd[pos] = str(probe)
    checked["flac_enc_unpack"] = str(probe_obj)
    run([*cmd[:link], *checked.values(), *cmd[link+1:], *flags], cwd=build)
    for ch, block in CASES:
        pcm = profile_input(ch, block * 2 + 1, "texture")
        raw = temp / "san.raw"; raw.write_bytes(pcm)
        flac = temp / "san.flac"
        result = packet_api(exe, raw, ch, 44100, block, 1, flac)
        assert tuple(map(int, succeeded(result).split()))[2:4] == (3, block*2+1)
        independent(flac.read_bytes(), pcm, ch, 44100)
    apis = {**stock_apis, "vive": exe, "probe": probe}
    wide = [wide_case(root, apis, temp, b, ch, 32, 65, mode, None)
            for b, ch, mode in ((24, 8, None), (32, 8, None), (32, 2, "left_side"),
                                (32, 2, "right_side"), (32, 2, "mid_side"))]
    errors = wide_refusals(apis, temp)
    raw = temp / "denial.s24le"
    result = packet_api(exe, raw, 8, 44100, 32, 1, "-", 24, VIVE_FLAC_ENCODE_DENY_SCRATCH="1")
    assert result.returncode == 23 and b"Cannot allocate memory" in result.stderr and b"published 0 packets" in result.stderr
    assert result.stderr.count(b"FLAC scratch allocation denied") == 1
    return dict(instrumented=["registered FFmpeg flacenc.o", "checked frame and digest exports", "AVCodec client"],
                sanitizers=["address", "undefined"], pcm16_cases=4, wide_cases=wide, errors=errors, scratch_denial="ENOMEM")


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
            assert sizes["stock"] == sizes["vive"] and digests["stock"] == digests["vive"]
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
    p.add_argument("--xiph", type=Path, help="independent Xiph flac to decode each wide seekable and live stream")
    p.add_argument("--source-label", help="source description for these particular binaries")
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
        xiph = args.xiph.resolve() if args.xiph else None
        report = dict(ffmpeg_release=RELEASE, ffmpeg_revision=REVISION, source=args.source_label, configurations=configs, fate=results,
                      executable_bytes={name:(root/name/"ffmpeg").stat().st_size for name in ("stock","vive")},
                      registered_imports=symbols,
                      independent_decoder=f"libsndfile {soundfile.__libsndfile_version__} via soundfile {soundfile.__version__}",
                      os=f"{platform.system()} {platform.release()}", arch=platform.machine(),
                      cpu=(subprocess.check_output(["sysctl","-n","machdep.cpu.brand_string"],text=True).strip()
                           if platform.system()=="Darwin" else platform.processor()),
                      compiler=subprocess.check_output([args.cc,"--version"],text=True).splitlines()[0],
                      differential=corpus(root,apis,temp), errors=refusals(root,apis,temp),
                      selected_paths=selected_paths(root,apis,temp,args.samples),
                      explicit_profiles=explicit_profiles(root,apis),
                      xiph=subprocess.check_output([xiph, "--version"], text=True).strip() if xiph else None,
                      wide=wide_shapes(root, apis, temp, xiph), wide_refusals=wide_refusals(apis, temp),
                      negotiated_depths=negotiated_depths(root), digest_inputs=digest_inputs(root,args.cc,temp))
        if args.sanitize:
            report["sanitizers"] = sanitize(root,args.cc,temp,args.vive_root.resolve(),apis)
        if args.profile:
            report["profile"] = profile(apis,temp,args.pairs,args.target_samples)
    if args.report:
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report.get("profile",{}).get("summary",report["errors"]),indent=2))


if __name__ == "__main__":
    main()
