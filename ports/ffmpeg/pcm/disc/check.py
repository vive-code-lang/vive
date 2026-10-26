"""Compare complete registered disc PCM payloads and public AVCodec outcomes to pin 8.1.1."""
import argparse
import ctypes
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
PIN = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
DVD_RATES = [48000, 96000, 44100, 32000]
BD_RATES = {48000: 1, 96000: 4, 192000: 5}
# Physical wire slots map to native frame channels; None is the silent slot.
BD_ORDER = {1: (0, None), 3: (0, 1), 4: (0, 1, 2, None), 5: (0, 1, 2, None),
            6: (0, 1, 2, 3), 7: (0, 1, 2, 3), 8: (0, 1, 2, 3, 4, None),
            9: (0, 1, 2, 4, 5, 3), 10: (0, 1, 2, 5, 3, 4, 6, None),
            11: (0, 1, 2, 6, 4, 5, 7, 3)}


def native(values, bits, order=sys.byteorder):
    width = 2 if bits == 16 else 4
    return b"".join(v.to_bytes(width, order) for v in values)


def values(count, bits, seed):
    width = 16 if bits == 16 else 32
    hi = 1 << (width - 1)
    edges = [0, 1, hi - 1, hi, hi + 1, 2 * hi - 1, 0xabc if bits == 16 else 0x89abcdef]
    rng = random.Random(seed)
    return (edges + [rng.getrandbits(width) for _ in range(count)])[:count]


def dvd_packet(seq, bits, channels, rate):
    tag = ((bits - 16) // 4 << 6) | DVD_RATES.index(rate) << 4 | channels - 1
    wire = bytearray([12, tag, 128])
    if bits == 16:
        return bytes(wire) + native(seq, 16, "big")
    lanes = 2 if channels == 1 else 4
    for i in range(0, len(seq), lanes):
        group = seq[i:i + lanes]
        assert len(group) == lanes
        wire.extend(native((v >> 16 for v in group), 16, "big"))
        if bits == 24:
            wire.extend((v >> 8) & 255 for v in group)
        else:
            for a, b in zip(group[::2], group[1::2]):
                wire.append(((a >> 8) & 240) | ((b >> 12) & 15))
    return bytes(wire)


def bd_packet(seq, bits, layout, rate, padding=0, encode=False):
    slots = BD_ORDER[layout]
    channels = sum(x is not None for x in slots)
    width = bits // 8
    shift = 0 if bits == 16 or encode and layout == 11 else 8
    body = bytearray()
    for i in range(0, len(seq), channels):
        for channel in slots:
            value = (seq[i + channel] >> shift) if channel is not None else padding
            body.extend((value & ((1 << bits) - 1)).to_bytes(width, "big"))
    return len(body).to_bytes(2, "big") + bytes([layout << 4 | BD_RATES[rate], 64 if bits == 16 else 192]) + body


def run(exe, direction, codec, records, layout=1, rate=48000, bits=16, env=None):
    raw = b"".join(struct.pack(">I", len(data)) + data for data in records)
    p = subprocess.run([exe, direction, "pcm_" + codec, str(layout), str(rate), str(bits)],
                       input=raw, capture_output=True, timeout=12, check=True, env={**os.environ, **(env or {})})
    return p.stdout, [line.split() for line in p.stderr.decode().splitlines()]


def checked(clients, counts, direction, codec, records, **kw):
    stock, vive = [run(exe, direction, codec, records, **kw) for exe in clients]
    assert stock == vive, (direction, codec, kw, [len(x[0]) for x in (stock, vive)], stock[1], vive[1])
    counts[codec][direction + "_scenarios"] += 1
    counts[codec][direction + "_records"] += len(records)
    return stock


def quantized(seq, bits):
    mask = 0xffff if bits == 16 else ((1 << bits) - 1) << (32 - bits)
    return native((v & mask for v in seq), bits)


def decoded(row, bits, channels, rate, samples):
    assert row[0] == "FRAME" and int(row[3]) == samples and int(row[4]) >= 17
    assert int(row[6]) == rate and int(row[7]) == channels and int(row[9]) == bits, row


def dvd_checks(clients, counts):
    for bits in (16, 20, 24):
        for channels in range(1, 9):
            for rate in DVD_RATES:
                seq = values(12 * channels, bits, rate + channels + bits)
                packet = dvd_packet(seq, bits, channels, rate)
                raw, log = checked(clients, counts, "decode", "dvd", [packet])
                assert raw == quantized(seq, bits)
                frame, = [x for x in log if x[0] == "FRAME"]
                decoded(frame, bits, channels, rate, 12)
                assert int(frame[10]) == bits and int(frame[11]) == channels * bits * rate
    for layout in (1, 3, 9, 11):
        channels = sum(x is not None for x in BD_ORDER[layout])
        for bits in (16, 24):
            for rate in (48000, 96000):
                _, opened = checked(clients, counts, "encode", "dvd", [], layout=layout, rate=rate, bits=bits)
                if bits * rate * channels > 9800000:
                    assert int(opened[0][1]) < 0
                    counts["dvd"]["bitrate_rejections"] += 1
                    continue
                frame_size = int(opened[0][3])
                assert int(opened[0][1]) == 0 and frame_size > 0
                # Send a normal frame then a final frame ending inside a block.
                spb = 1 if bits == 16 or channels == 8 else (4 // channels if channels in (1, 2, 4) else 4)
                lengths = [frame_size, 9]
                frames = [values(n * channels, bits, n + rate) for n in lengths]
                raw, log = checked(clients, counts, "encode", "dvd", [native(v, bits) for v in frames],
                                   layout=layout, rate=rate, bits=bits)
                expected = [dvd_packet(v[:n // spb * spb * channels], bits, channels, rate) for n, v in zip(lengths, frames)]
                packets = [x for x in log if x[0] == "PACKET"]
                assert len(packets) == 2 and raw == b"".join(expected), (layout, bits, rate, log)
                assert [int(x[2]) for x in packets] == list(map(len, expected))
                assert [int(x[4]) for x in packets] == lengths


def bd_checks(clients, counts):
    for layout, slots in BD_ORDER.items():
        channels = sum(x is not None for x in slots)
        for bits in (16, 24):
            for rate in BD_RATES:
                n = 240 if bits == 16 else 360
                seq = values(n * channels, bits, rate + layout + bits)
                raw, log = checked(clients, counts, "encode", "bluray", [native(seq, bits)],
                                   layout=layout, rate=rate, bits=bits)
                assert raw == bd_packet(seq, bits, layout, rate, encode=True), (layout, bits, rate, log)
                assert int(log[0][3]) == n
                packets = [x for x in log if x[0] == "PACKET"]
                assert len(packets) == 1 and int(packets[0][4]) == n
                # Nonzero wire padding must be skipped. The first two bytes
                # are informational to the decoder, so lie about payload size.
                packet = bd_packet(seq, bits, layout, rate, padding=0xabc)
                raw, log = checked(clients, counts, "decode", "bluray", [b"\xff\xff" + packet[2:]])
                assert raw == quantized(seq, bits)
                frame, = [x for x in log if x[0] == "FRAME"]
                decoded(frame, bits, channels, rate, n)
                assert int(frame[11]) == len(slots) * bits * rate


def boundaries(clients, counts):
    # Cross a packet boundary inside a wide group, then decode two additional
    # complete blocks in the second packet (nonzero destination offset).
    for bits in (16, 20, 24):
        for channels in (1, 2, 3, 4, 5, 6, 7, 8):
            spb = 1 if bits == 16 or channels == 8 else (4 // channels if channels in (1, 2, 4) else 4)
            seq = values(4 * spb * channels, bits, bits + channels)
            packet = dvd_packet(seq, bits, channels, 48000)
            block = (len(packet) - 3) // 4
            for cut in (1, block - 1):
                first = packet[:3 + block + cut]
                same = bytes([packet[0] ^ 1]) + packet[1:3]
                raw, log = checked(clients, counts, "decode", "dvd", [first, same + packet[len(first):]])
                assert raw == quantized(seq, bits)
                assert [int(x[3]) for x in log if x[0] == "FRAME"] == [spb, 3 * spb]
    seq = values(16, 20, 99)
    packet = dvd_packet(seq, 20, 2, 48000)
    first = packet[:14]  # one group plus one trailing byte
    # Header cache includes DRC byte and the emphasis bits. Both discard carry.
    for mask, byte in ((1, 2), (128, 0)):
        header = bytearray(packet[:3])
        header[byte] ^= mask
        raw, log = checked(clients, counts, "decode", "dvd", [first, bytes(header) + packet[3:]])
        assert raw == quantized(seq[:4] + seq, 20)
    # A middle packet too short to finish a pending block is rejected by
    # ff_get_buffer. The following packet can still complete the prior carry.
    raw, log = checked(clients, counts, "decode", "dvd", [first, packet[:3] + b"X", packet[:3] + packet[14:]])
    assert raw == quantized(seq, 20)
    assert next(int(x[2]) for x in log if x[:2] == ["SEND", "1"]) < 0
    # An invalid new header clears pending carry before it reports failure.
    raw, log = checked(clients, counts, "decode", "dvd", [first, b"\x0c\xc1\x80x", packet])
    assert raw == quantized(seq[:4] + seq, 20)
    changed = dvd_packet(values(12, 24, 88), 24, 3, 44100)
    raw, log = checked(clients, counts, "decode", "dvd", [first, changed])
    assert raw == quantized(seq[:4], 20) + quantized(values(12, 24, 88), 24)
    for codec, bad in {
        "dvd": [b"\0", b"\0\0", b"\x0c\xc0\x80\0", b"\x0c\x80\x80", b"\x0c\x80\x80\0"],
        "bluray": [b"\0", b"\0\0\0", bytes.fromhex("00003180"), bytes.fromhex("00003240"),
                   bytes.fromhex("00002140"), bytes.fromhex("000031c0"), bytes.fromhex("000031c000")],
    }.items():
        for packet in bad:
            raw, log = checked(clients, counts, "decode", codec, [packet])
            assert not raw and not any(x[0] == "FRAME" for x in log), (codec, packet, log)
            assert any(x[0] == "SEND" and int(x[2]) < 0 for x in log)
    for bits in (16, 24):
        seq = values(18, bits, 11)
        packet = bd_packet(seq, bits, 9, 48000)
        raw, log = checked(clients, counts, "decode", "bluray", [packet + b"\xff"])
        assert raw == quantized(seq, bits)
    # One decoder context can change sample format, rate and channel order.
    seq24, seq16 = values(32, 24, 12), values(5, 16, 13)
    p24, p16 = bd_packet(seq24, 24, 11, 192000), bd_packet(seq16, 16, 1, 48000, padding=0x123)
    raw, log = checked(clients, counts, "decode", "bluray", [p24, p16])
    assert raw == quantized(seq24, 24) + quantized(seq16, 16)
    frames = [x for x in log if x[0] == "FRAME"]
    decoded(frames[0], 24, 8, 192000, 4)
    decoded(frames[1], 16, 1, 48000, 5)
    # Public encoder admission also checks layout and rate.
    for codec, layout, rate in (("dvd", 4, 48000), ("dvd", 3, 44100), ("bluray", 3, 44100)):
        _, log = checked(clients, counts, "encode", codec, [], layout=layout, rate=rate)
        assert int(log[0][1]) < 0
        counts[codec]["format_rejections"] += 1


def guard_spans(out):
    with tempfile.TemporaryDirectory() as tmp:
        shared = Path(tmp) / ("disc.dylib" if sys.platform == "darwin" else "disc.so")
        subprocess.run([os.environ.get("CC", "cc"), "-dynamiclib" if sys.platform == "darwin" else "-shared",
                        *sorted((out / "link").glob("*.o")), "-o", shared], check=True)
        lib = ctypes.CDLL(str(shared))
        word = ctypes.c_uint64
        counts = dict(transfers=0, short_source_refusals=0, short_target_refusals=0)
        for codec, configs in (("dvd", [(ch, 0, bits) for ch in range(1, 9) for bits in (16, 20, 24)]),
                               ("bluray", [(sum(x is not None for x in slots), layout, bits)
                                           for layout, slots in BD_ORDER.items() for bits in (16, 24)])):
            for channels, layout, bits in configs:
                seq = values(8 * channels, bits, bits + channels)
                for order in ("little", "big"):
                    for encode in (False, True):
                        if codec == "dvd" and encode and bits == 20:
                            continue
                        if codec == "dvd":
                            packet = dvd_packet(seq, bits, channels, 48000)[3:]
                        else:
                            packet = bd_packet(seq, bits, layout, 48000, padding=0 if encode else 0xabc, encode=encode)[4:]
                        quant = 0 if bits == 16 else 32 - bits
                        mask = 0xffff if bits == 16 else (0xffffffff << quant) & 0xffffffff
                        src = native(seq, bits, order) if encode else packet
                        expected = packet if encode else native((v & mask for v in seq), bits, order)
                        params = [bits, channels, *([layout] if codec == "bluray" else []), int(order == "big")]
                        fn = getattr(lib, "vive_" + codec + ("_encode" if encode else "_decode"))
                        fn.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t,
                                       *([word] * len(params)), ctypes.POINTER(word)]
                        fn.restype = ctypes.c_bool
                        # Both views start one byte after their actual allocations.
                        source = ctypes.create_string_buffer(b"\xab" + src)
                        for in_size, cap, success in ((len(src), len(expected), True),
                                                      (len(src) - 1, len(expected), False),
                                                      (len(src), len(expected) - 1, False)):
                            dest = ctypes.create_string_buffer(b"\x9c" + b"\xdb" * len(expected) + b"\x9c")
                            written = word(0x55)
                            ret = fn(ctypes.byref(source, 1), in_size, ctypes.byref(dest, 1), cap, *params,
                                     ctypes.byref(written))
                            assert ret == success, (codec, encode, bits, channels, in_size, cap)
                            if success:
                                assert written.value == len(expected) and dest.raw[1:-2] == expected
                                counts["transfers"] += 1
                            else:
                                assert dest.raw[1:-2] == b"\xdb" * len(expected)
                                counts["short_source_refusals" if in_size < len(src) else "short_target_refusals"] += 1
                            assert dest.raw[0] == dest.raw[-2] == 0x9c
        return counts


def registered_refusals(out):
    evidence = {}
    for codec, stem in (("dvd", "pcm-dvd"), ("bluray", "pcm-bluray")):
        for encode in (False, True):
            direction = "encode" if encode else "decode"
            label = codec + "_" + direction
            n = (240 if codec == "bluray" else 8)
            seq = values(n * 2, 16, n)
            packet = dvd_packet(seq, 16, 2, 48000) if codec == "dvd" else bd_packet(seq, 16, 3, 48000)
            args = (direction, codec, [native(seq, 16) if encode else packet])
            obj = out / "vive/libavcodec" / (stem + ("enc" if encode else "") + ".o")
            symbols = subprocess.check_output(["nm", "-u", obj], text=True).splitlines()
            assert any(s.split()[-1].lstrip("_") == "vive_" + label for s in symbols)
            raw, log = run(out / "vive/disc-api-reject", *args, layout=3)
            assert not raw and ["REFUSE", "vive_" + label] in log and not any(x[0] in ("FRAME", "PACKET") for x in log)
            assert any(x[0] == "SEND" and int(x[2]) < 0 for x in log), log
            short, narrow = run(out / "vive/disc-api", *args, layout=3, env={"DISC_SHORT_FRAME": "1"})
            assert not short and not any(x[0] in ("FRAME", "PACKET") for x in narrow)
            assert any(x[0] == "SEND" and int(x[2]) < 0 for x in narrow), narrow
            evidence[label] = {"registered_object": str(obj.relative_to(out / "vive")), "vive_import": "vive_" + label,
                               "linked_refusal_send": next(int(x[2]) for x in log if x[0] == "SEND"),
                               "undersized_frame_send": next(int(x[2]) for x in narrow if x[0] == "SEND")}
    return evidence


def minimum_dvd_frame(out, probe):
    # Stock enters its 24-bit do/while with zero blocks. Its observable
    # result on this build is a DVD header with no payload and duration one.
    records = [native([0x12345678], 24)]
    raw, log = run(out / "vive/disc-api", "encode", "dvd", records, bits=24)
    packet, = [x for x in log if x[0] == "PACKET"]
    assert raw == bytes.fromhex("0c8080") and list(map(int, packet[2:5])) == [3, 17, 1]
    result = {"vive_packet_hex": raw.hex(), "packet_duration": int(packet[4])}
    if probe:
        stock, stock_log = run(out / "stock/disc-api", "encode", "dvd", records, bits=24)
        assert (stock, stock_log) == (raw, log)
        result["stock_packet_hex"] = stock.hex()
        result["matched_public_metadata"] = True
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True, help="build.py output directory")
    ap.add_argument("--results", type=Path)
    ap.add_argument("--probe-stock-short", action="store_true", help="also run the zero-block stock encoder in a timed child")
    a = ap.parse_args()
    builds = a.out.resolve()
    clients = [builds / mode / "disc-api" for mode in ("stock", "vive")]
    counts = {k: dict(decode_scenarios=0, encode_scenarios=0, decode_records=0, encode_records=0,
                      bitrate_rejections=0, format_rejections=0) for k in ("dvd", "bluray")}
    dvd_checks(clients, counts)
    bd_checks(clients, counts)
    boundaries(clients, counts)
    result = dict(ffmpeg_revision=PIN, ffmpeg_release="8.1.1", host=platform.platform(), machine=platform.machine(),
                  byteorder=sys.byteorder, public_avcodec=counts, exports=guard_spans(builds),
                  registered_refusals=registered_refusals(builds),
                  zero_block_dvd_frame=minimum_dvd_frame(builds, a.probe_stock_short))
    data = json.dumps(result, indent=2) + "\n"
    if a.results:
        a.results.write_text(data)
    print(data, end="")


if __name__ == "__main__":
    main()
