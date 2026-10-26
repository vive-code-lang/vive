"""Public FFmpeg AES3 packet, phase, sample, malformed-stream and non-PCM policy comparison."""
import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import platform
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from pcm.s302m import build
from avclient import client_link
from pipe_test import drain_while_feeding
from reference import REVISION

LAYOUTS = {2: 3, 4: 6, 6: 9, 8: 11}


def client(ff, output, archive=None):
    args = client_link(ff)
    i = args.index("ffprobe_g")
    args[i:i + 1] = [output, "-std=c11", "-I", ff, "-I", (ff / "src").resolve(), HERE / "api.c"]
    if archive:
        args[args.index("-lvive_s302m")] = archive
    subprocess.run(args, cwd=ff, check=True)
    return output


def run(exe, direction, records, layout=3, bits=16, rate=48000, mode=3, **extra):
    io = b"".join(struct.pack(">I", len(record)) + record for record in records)
    args = [exe, direction, "s302m", str(layout), str(rate), str(bits)]
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0,
                          env=dict(os.environ, AES3_BITS=str(bits), AES3_NON_PCM=str(mode), VIVE_AES3_TRACE="1", **extra)) as child:
        data, err = drain_while_feeding(child, io, timeout=15)
        if child.returncode:
            raise subprocess.CalledProcessError(child.returncode, args, data, err)
    rows = err.decode().splitlines()
    return data, [x.split() for x in rows if not x.startswith("VIVE_AES3")], [x.split() for x in rows if x.startswith("VIVE_AES3")]


def equal(clients, direction, records, **options):
    stock, prod, hooked = [run(exe, direction, records, **options) for exe in clients]
    assert stock[:2] == prod[:2] == hooked[:2], (direction, options, stock[1], prod[1], hooked[1])
    assert stock[2] == prod[2] == []
    return hooked


def packet(words, ch, bits, phase=0, fill=0):
    mask = (1 << bits) - 1
    output = bytearray()
    for i in range(0, len(words), 2):
        # Each sample's bits travel low significance first, followed by four auxiliary bits.
        framing = 8 if (phase + i // ch) % 192 == 0 else 0
        wire = (f"{words[i] & mask:0{bits}b}"[::-1] + f"{framing:04b}"[::-1] +
                f"{words[i + 1] & mask:0{bits}b}"[::-1] + "0000")
        output.extend(int(wire, 2).to_bytes(len(wire) // 8, "big"))
    header = (len(output) << 16) | ((ch // 2 - 1) << 14) | ((bits // 4 - 4) << 4) | fill
    return header.to_bytes(4, "big") + output


def raw(words, bits, order=sys.byteorder, low=False):
    width = 2 if bits == 16 else 4
    shift = width * 8 - bits
    return b"".join(((v << shift) | ((i * 37) % (1 << shift) if low else 0)).to_bytes(width, order)
                    for i, v in enumerate(words))


def domain(clients):
    rows = []
    for ch, layout in LAYOUTS.items():
        for bits in (16, 20, 24):
            rng = random.Random(409 * ch + bits)
            frame_lengths = (1, 190, 1, 2, 197)
            chunks = [[rng.randrange(1 << bits) for _ in range(n * ch)] for n in frame_lengths]
            phase = 0
            packets = []
            for values in chunks:
                packets.append(packet(values, ch, bits, phase))
                phase = (phase + len(values) // ch) % 192
            encoded, logs, trace = equal(clients, "encode", [raw(v, bits, low=True) for v in chunks], layout=layout, bits=bits)
            assert encoded == b"".join(packets) and len(trace) == len(chunks)
            assert [int(x[4]) for x in logs if x[0] == "PACKET"] == list(frame_lengths)
            decoded, logs, trace = equal(clients, "decode", packets)
            assert decoded == b"".join(raw(v, bits) for v in chunks) and len(trace) == len(chunks)
            rows.append(dict(channels=ch, bits=bits, records=len(chunks), frames=sum(frame_lengths), phase=phase))
    return rows


def policy(clients):
    rows = []
    for bits, magics in ((16, (0xf872, 0x4e1f)), (20, (0x6f872, 0x54e1f)), (24, (0x96f872, 0xa54e1f))):
        a, b = magics
        for dtype in (0, 1, 17, 31):
            for leading, intact, trailer, ch in ((2, True, True, 2), (5, True, True, 2), (1, True, True, 2),
                                                 (2, False, True, 2), (2, True, False, 2), (2, True, True, 4)):
                words = [0] * (2 * leading) + [a if intact else a ^ 1, b]
                if trailer:
                    words += [dtype << (bits - 16), 0]
                words += [0] * (-len(words) % ch)
                hit = ch == 2 and leading >= 2 and intact and trailer
                pkt = packet(words, ch, bits)
                for mode in range(4):
                    data, logs, traces = equal(clients, "decode", [pkt], mode=mode)
                    action = 2 if hit and mode == 3 else 1 if hit and mode == 1 else 0
                    assert len(traces) == 1 and traces[0][2:4] == [str(action), str(dtype if hit else 32)]
                    assert data == (b"" if action else raw(words, bits))
                    rows.append((hit, action))
    return dict(cases=len(rows), recognized=sum(hit for hit, _ in rows),
                drop=sum(action == 1 for _, action in rows), patchwelcome=sum(action == 2 for _, action in rows))


def packet_edges(clients):
    good = packet([0, 1, 0x8000, 0xffff] * 3, 2, 16)
    packets = []
    for ch, layout in LAYOUTS.items():
        for b in (16, 20, 24):
            data = packet([v % (1 << b) for v in range(ch * 3)], ch, b)
            group = (ch // 2) * ((b + 4) // 4)
            # Full groups followed by trailing data; header ID and alignment fields are ignored by FFmpeg.
            for residue in {1, group - 1}:
                payload = data[4:] + bytes(range(residue))
                header = (int.from_bytes(data[:4], "big") & 0xffff) | ((len(payload)) << 16) | 0x3fcf
                result, _, trace = equal(clients, "decode", [header.to_bytes(4, "big") + payload])
                assert result == raw(range(ch * 3), b) and trace, (ch, b)
            packets.extend((bytes((1,)), bytes((0, 0, 0, 0)), bytes((0, 2, 0, 0, 0)),
                            (0x10000 | ((ch // 2 - 1) << 14) | 0x30).to_bytes(4, "big") + b"x",
                            (0x10000 | ((ch // 2 - 1) << 14) | ((b - 16) << 2)).to_bytes(4, "big") + b"x"))
            # A bad packet may alter AVCodecContext metadata; confirm the publicly observed next valid frame.
            equal(clients, "decode", [good, packets[-1], data])
    for i in range(0, len(packets), 5):
        equal(clients, "decode", packets[i:i + 5])
    invalid_encoders = 0
    for layout in (1, 4, 5, 8, 10):
        for bits in (16, 24):
            data, logs, traces = equal(clients, "encode", [], layout=layout, bits=bits)
            assert not data and not traces and int(next(x for x in logs if x[0] == "OPEN")[1]) < 0
            invalid_encoders += 1
    invalid_rates = 0
    for rate in (32000, 44100, 96000):
        data, rows, trace = equal(clients, "encode", [], rate=rate)
        assert not data and not trace and int(next(x for x in rows if x[0] == "OPEN")[1]) < 0
        invalid_rates += 1
    selected = {}
    for requested in (-1, 0, 1, 17, 19, 20, 21, 23, 24, 25, 31):
        data, _, traces = equal(clients, "encode", [bytes(16)], bits=requested)
        depth = 16 + 4 * (data[3] >> 4)
        assert depth == (20 if requested != 0 and requested <= 20 else 24) and traces
        selected[requested] = depth
    # Two adjacent stereo 16-bit receive sizes straddle the 16-bit payload field.
    for samples, fits in ((13107, True), (13108, False)):
        data, _, traces = equal(clients, "encode", [bytes(samples * 4)], bits=16)
        assert bool(data) == bool(traces) == fits
    for direction, value in (("encode", raw([1, 2, 3, 4], 16)), ("decode", good)):
        short, logs, trace = run(clients[2], direction, [value], VIVE_AES3_NARROW=direction)
        assert not short and not trace and any(x[0] in ("SEND", "NEXT") and int(x[2]) < -1000 for x in logs)
        env = {"DISC_SHORT_FRAME": "1"}
        short, logs, trace = run(clients[1], direction, [value], **env)
        assert not short and not trace and any(x[0] in ("SEND", "NEXT") and int(x[2]) < -1000 for x in logs)
    frames = [[i & 0xffff for i in range(n * 2)] for n in (190, 3, 5)]
    data, logs, trace = run(clients[2], "encode", [raw(v, 16) for v in frames], AES3_FAIL_ENCODE_AT="1")
    expected = packet(frames[0], 2, 16) + packet(frames[2], 2, 16, phase=190)
    assert data == expected and [x[2:4] for x in trace] == [["0", "190"], ["190", "3"]], (logs, trace)
    return {"malformed_records": len(packets), "unsupported_encoder_rates": invalid_rates,
            "encode_phase_after_refusal": [x[2:4] for x in trace], "invalid_encoder_opens": invalid_encoders, "selected_depth": selected,
            "short_target_refusals": 2, "short_frame_refusals": 2, "maximum_payload_boundary": [13107, 13108]}


def spans(base, tmp):
    so = tmp / ("aes3.dylib" if sys.platform == "darwin" else "aes3.so")
    flag = "-dynamiclib" if sys.platform == "darwin" else "-shared"
    subprocess.run([os.environ.get("CC", "cc"), flag, *sorted((base / "link").glob("vive_*.o")), "-o", so], check=True)
    lib, word, ptr = ct.CDLL(str(so)), ct.c_uint64, ct.c_void_p
    via = ct.POINTER(word)
    views = [ptr, ct.c_size_t, ptr, ct.c_size_t]
    pack, unpack, head = lib.vive_aes3_pack, lib.vive_aes3_unpack, lib.vive_aes3_header
    for fn, args in ((pack, views + [word] * 4 + [via] * 2), (unpack, views + [word] * 4 + [via] * 3),
                     (head, [ptr, ct.c_size_t] + [via] * 5)):
        fn.restype, fn.argtypes = ct.c_bool, args
    flags = {"native_endian_transfers": 0, "refused_preflights": 0, "headers": 0}
    for ch in LAYOUTS:
        for depth in (16, 20, 24):
            values = [(j * 8217 + 293) % (1 << depth) for j in range(13 * ch)]
            wire = packet(values, ch, depth, phase=191)
            for order in ("little", "big"):
                data, endian = raw(values, depth, order), int(order == "big")
                backing = (ct.c_ubyte * (len(data) + len(wire) + 9))()
                backing[1:1 + len(data)] = data
                encoded = (ct.c_ubyte * (len(wire) + 3))(*([0xa5] * (len(wire) + 3)))
                decoded = (ct.c_ubyte * (len(data) + 3))(*([0x5a] * (len(data) + 3)))
                outs = [word(999) for _ in range(5)]
                p = [ct.byref(x) for x in outs]
                assert pack(ct.byref(backing, 1), len(data), ct.byref(encoded, 1), len(wire) + 1,
                            ch, depth, endian, 191, *p[:2])
                assert bytes(encoded) == b'\xa5' + wire + b'\xa5' * 2 and [x.value for x in outs[:2]] == [len(wire), 12]
                assert head(ct.byref(encoded, 1), len(wire), *p)
                assert [x.value for x in outs] == [ch, depth, 13, len(wire) - 4, 48000 * ch * (depth + 4) + 1536000 // 13]
                flags["headers"] += 1
                assert unpack(ct.byref(encoded, 5), len(wire) - 4, ct.byref(decoded, 1), len(data) + 1,
                              ch, depth, endian, 3, *p[:3])
                assert bytes(decoded) == b'\x5a' + data + b'\x5a' * 2 and [x.value for x in outs[:3]] == [len(data), 0, 32]
                flags["native_endian_transfers"] += 2
                guards = [bytes(x) for x in (backing, encoded, decoded)]
                bad = [(pack, [ct.byref(backing, 1), len(data), ct.byref(encoded, 1), len(wire) - 1, ch, depth, endian, 191, *p[:2]]),
                       (pack, [ct.byref(backing, 1), len(data) - 1, ct.byref(encoded, 1), len(wire), ch, depth, endian, 191, *p[:2]]),
                       (pack, [ct.byref(backing, 1), len(data), ct.byref(backing, 2), len(wire), ch, depth, endian, 191, *p[:2]]),
                       (pack, [ct.byref(backing, 1), len(data), ct.byref(encoded, 1), len(wire), ch, depth, endian, 192, *p[:2]]),
                       (unpack, [ct.byref(encoded, 5), len(wire) - 5, ct.byref(decoded, 1), len(data), ch, depth, endian, 3, *p[:3]]),
                       (unpack, [ct.byref(encoded, 5), len(wire) - 4, ct.byref(decoded, 1), len(data) - 1, ch, depth, endian, 3, *p[:3]]),
                       (unpack, [ct.byref(encoded, 5), len(wire) - 4, ct.byref(decoded, 1), len(data), ch, depth, endian, 4, *p[:3]])]
                for fn, args in bad:
                    for x in outs:
                        x.value = 999
                    assert not fn(*args) and all(x.value == 999 for x in outs)
                    assert guards == [bytes(x) for x in (backing, encoded, decoded)]
                    flags["refused_preflights"] += 1
    return flags


def changed(base, core, tmp, stock):
    source = tmp / "ports/ffmpeg/pcm/s302m/aes3.vive"
    source.parent.mkdir(parents=True)
    source.write_bytes((HERE / "aes3.vive").read_bytes())
    # Change only the shared byte reversal and relink the same production AVCodec object.
    module = Path("core/std/bit_reverse.vive")
    (tmp / module).parent.mkdir(parents=True)
    original = (build.CORE.parent / module).read_text()
    (tmp / module).write_text(original.replace("  shr value value 8", "  shr value value 8\n  xor value value 1"))
    link = tmp / "changed-link"
    build.library(link, core / ".lake/build/bin/nativeC", os.environ.get("CC", "cc"), core / "runtime", source)
    mark = client(base / "vive", tmp / "changed-api", link / "libvive_s302m.a")
    observations = {"encoded_payload_bytes": 0, "decoded_sample_lanes": 0}
    for ch, layout in LAYOUTS.items():
        for bits in (16, 20, 24):
            vals = [(i * 5657 + 71) % (1 << bits) for i in range(ch * 9)]
            plain = packet(vals, ch, bits)
            encoded, logs, _ = run(mark, "encode", [raw(vals, bits)], layout=layout, bits=bits)
            assert encoded == plain[:4] + bytes(x ^ 1 for x in plain[4:]) and encoded != plain
            # Flipping the low output bit of reversing a byte is equivalent to flipping the high input bit.
            control = plain[:4] + bytes(x ^ 128 for x in plain[4:])
            reference, _, _ = run(stock, "decode", [control], mode=0)
            alternative, _, _ = run(mark, "decode", [plain], mode=0)
            assert alternative == reference != raw(vals, bits)
            observations["encoded_payload_bytes"] += len(encoded) - 4
            observations["decoded_sample_lanes"] += len(vals)
    return observations


def transport(exes):
    raw_in = b"".join(((j * 281 + 419) % 65536).to_bytes(2, "little") for j in range(2 * 8192))
    containers, packets = [], []
    for build in exes:
        ff = build / "ffmpeg"
        p = subprocess.run([ff, "-v", "error", "-f", "s16le", "-ar", "48000", "-ch_layout", "stereo",
                            "-i", "pipe:0", "-c:a", "s302m", "-strict", "experimental", "-f", "mpegts", "pipe:1"],
                           input=raw_in, capture_output=True, check=True)
        containers.append(p.stdout)
        q = subprocess.run([ff, "-v", "error", "-f", "mpegts", "-i", "pipe:0", "-map", "0:a:0",
                            "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"], input=p.stdout, capture_output=True, check=True)
        assert q.stdout == raw_in
        meta = subprocess.run([build / "ffprobe", "-v", "error", "-f", "mpegts", "-select_streams", "a:0",
                               "-show_entries", "packet=pts,dts,duration,size", "-of", "json", "pipe:0"],
                              input=p.stdout, capture_output=True, check=True)
        packets.append(json.loads(meta.stdout)["packets"])
    assert containers[0] == containers[1] == containers[2] and packets[0] == packets[1] == packets[2]
    return {"raw_bytes": len(raw_in), "transport_bytes": len(containers[0]), "packets": packets[0]}


def main(a):
    base, hooks = a.build.resolve(), a.hooks.resolve()
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        clients = [client(f, tmp / label) for f, label in ((base / "stock", "stock"), (base / "vive", "vive"), (hooks / "vive", "hooks"))]
        result = {"ffmpeg": REVISION, "compiler_revision": a.revision, "architecture": platform.machine(),
                  "system": platform.system(), "cc": subprocess.check_output([os.environ.get("CC", "cc"), "--version"], text=True).splitlines()[0],
                  "registered": domain(clients), "burst_policy": policy(clients), "edges": packet_edges(clients),
                  "direct": spans(base, tmp), "mpegts": transport((base / "stock", base / "vive", hooks / "vive"))}
        result["object_imports"] = {}
        for unit in ("s302m", "s302menc"):
            nm = subprocess.check_output(["nm", "-u", base / "vive/libavcodec" / (unit + ".o")], text=True)
            result["object_imports"][unit] = sorted(s for s in (l.split()[-1].lstrip("_") for l in nm.splitlines() if l.strip())
                                                   if s.startswith("vive_"))
        assert result["object_imports"] == {"s302m": ["vive_aes3_header", "vive_aes3_unpack"],
                                           "s302menc": ["vive_aes3_format", "vive_aes3_pack", "vive_aes3_packet_size"]}
        if a.core:
            result["source_change"] = changed(base, a.core.resolve(), tmp, clients[0])
        if a.out:
            a.out.write_text(json.dumps(result, indent=2) + "\n")
    print("Registered SMPTE 302M encoder and decoder passed.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", type=Path, required=True)
    p.add_argument("--hooks", type=Path, required=True)
    p.add_argument("--revision", required=True)
    p.add_argument("--core", type=Path)
    p.add_argument("--out", type=Path)
    main(p.parse_args())
