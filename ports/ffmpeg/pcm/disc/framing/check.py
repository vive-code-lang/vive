"""Compare disc framing through FFmpeg's public API and inspect error-state transitions."""
import argparse
import ctypes
import importlib.util
import json
import os
from pathlib import Path
import platform
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("disc_payload_check", HERE.parent / "check.py")
payload = importlib.util.module_from_spec(spec)
spec.loader.exec_module(payload)
DVD_RATES = (48000, 96000, 44100, 32000)
BD_RATES = {1: 48000, 4: 96000, 5: 192000}
LAYOUTS = {1: (1, 4), 3: (2, 3), 4: (3, 7), 5: (3, 0x103), 6: (4, 0x107), 7: (4, 0x603),
           8: (5, 0x607), 9: (6, 0x60f), 10: (7, 0x637), 11: (8, 0x63f)}


def state_client(build):
    flags = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines() if "=" in line)
    exe = build / "framing-state"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-I", build, "-I", (build / "src").resolve(),
                    HERE / "state.c", "-o", exe, build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
                    *(["-L" + str(build.parent / "link")] if build.name == "vive" else []),
                    *shlex.split(flags["EXTRALIBS-avcodec"]), *shlex.split(flags["EXTRALIBS-avutil"])], check=True)
    return exe


def stream(clients, codec, packets, args=(), environment=None):
    data = b"".join(struct.pack(">I", len(p)) + p for p in packets)
    runs = [subprocess.run([exe, "pcm_" + codec, *map(str, args)], input=data, capture_output=True, check=True,
                           timeout=30, env={**os.environ, **(environment or {})}) for exe in clients]
    assert runs[0].stdout == runs[1].stdout, (codec, "frame bytes")
    logs = [r.stderr.decode().splitlines() for r in runs]
    if logs[0] != logs[1]:
        for i, (stock, vive) in enumerate(zip(*logs)):
            if stock != vive:
                raise AssertionError((i, logs[0][max(0, i-2):i+3], logs[1][max(0, i-2):i+3]))
        raise AssertionError((len(logs[0]), len(logs[1])))
    rows = {}
    for line in logs[0]:
        if line.startswith("STATE "):
            _, i, phase, ret, fmt, rate, coded, raw, channels, mask, br, frame, align = line.split()
            rows[int(i), phase] = tuple(map(int, (ret, fmt, rate, coded, raw, channels))) + (int(mask, 16),) + tuple(map(int, (br, frame, align)))
    return rows


def dvd_matrix(clients):
    packets, expected = [], []
    for tag in range(256):
        channels, rate, bits = (tag & 7) + 1, DVD_RATES[(tag >> 4) & 3], 16 + 4 * (tag >> 6)
        spb = 1 if bits == 16 or channels == 8 else (4 // channels if channels in (1, 2, 4) else 4)
        n = spb * channels * bits // 8
        header = bytes([tag, tag, 0x80 ^ tag])
        packets.append(header + bytes((j + tag) & 255 for j in range(n * 2)))
        expected.append((bits, channels, rate))
    rows = stream(clients, "dvd", packets)
    for i, (bits, ch, rate) in enumerate(expected):
        st = rows[i, "S"]
        assert st[3] == bits
        if bits == 28:
            assert st[0] < 0 and (i, "F") not in rows
        else:
            assert st[0] == 0 and st[2] == rate and st[4] == bits and st[5] == ch and st[7] == bits * ch * rate
    return {"packets": len(packets), "valid": 192, "invalid_depth": 64}


def bd_matrix(clients):
    packets, expected = [], []
    for quant in range(4):
        bits = (0, 16, 20, 24)[quant]
        for freq in range(16):
            for layout in range(16):
                i = len(packets)
                channels = LAYOUTS.get(layout, (1, 0))[0]
                size = ((channels + 1) // 2) * 2 * (3 if bits == 24 else 2) * 2
                # Exercise every reserved field along with independently false declared lengths.
                declared = (0, 65535, size, size + 1)[i % 4]
                packets.append(struct.pack(">HBB", declared, (layout << 4) + freq, (quant << 6) | (i & 63)) +
                               bytes((j + i) & 255 for j in range(size)))
                expected.append((bits, freq, layout))
    rows = stream(clients, "bluray", packets)
    accepted = 0
    for i, (bits, freq, layout) in enumerate(expected):
        st = rows[i, "S"]
        assert st[3] == bits
        if bits not in (16, 24) or freq not in BD_RATES or layout not in LAYOUTS:
            assert st[0] < 0 and (i, "F") not in rows
            continue
        accepted += 1
        ch, mask = LAYOUTS[layout]
        assert st[0] == 0 and st[2] == BD_RATES[freq] and st[5:7] == (ch, mask)
        assert st[7] == ((ch + 1) // 2) * 2 * bits * BD_RATES[freq]
    return {"packets": len(packets), "valid": accepted, "invalid_header": len(packets) - accepted}


def recovery(clients):
    dvd = payload.dvd_packet(payload.values(16, 20, 99), 20, 2, 48000)
    # The one-byte short header leaves the cached carry intact. An invalid new
    # depth clears it. After both outcomes, later full packets still decode.
    p = [dvd[:14], b"x", dvd[:3] + dvd[14:], dvd[:14], b"\x0c\xc1\x80x", dvd, dvd[:3], dvd]
    dvd_rows = stream(clients, "dvd", p)
    assert [dvd_rows[i, "S"][0] < 0 for i in range(len(p))] == [False, True, False, False, True, False, True, False]
    initial = payload.bd_packet(payload.values(16, 24, 13), 24, 11, 192000)
    final = payload.bd_packet(payload.values(8, 16, 14), 16, 1, 48000)
    bad_depth = struct.pack(">HBB", 234, 0xb5, 128)
    bad_rate = struct.pack(">HBB", 12, 0xb2, 64)
    bad_layout = struct.pack(">HBB", 23, 0x21, 64)
    q = [initial, b"x", bad_depth, bad_rate, bad_layout, final]
    rows = stream(clients, "bluray", q)
    ready = rows[0, "S"]
    assert rows[1, "S"][1:] == ready[1:]
    assert rows[2, "S"][3] == 20 and rows[2, "S"][4:] == ready[4:]
    assert rows[3, "S"][1:6] == (1, 0, 16, 24, 8)
    assert rows[4, "S"][5:8] == (0, 0, ready[7])
    assert rows[5, "S"][0] == 0 and rows[5, "S"][2:6] == (48000, 16, 24, 1)
    debug = {"DISC_FRAMING_DEBUG": "1"}
    stream(clients, "dvd", p, environment=debug)
    stream(clients, "bluray", q, environment=debug)
    fail = {"DISC_FRAMING_FAIL_ALLOC": "1"}
    with_fault = stream(clients, "dvd", [dvd[:14], dvd[:3] + dvd[14:], dvd[:3] + dvd[14:]], environment=fail)
    assert with_fault[1, "S"][0] < 0 and with_fault[2, "S"][0] == 0
    with_fault = stream(clients, "bluray", [initial, final, final], environment=fail)
    assert with_fault[1, "S"][0] < 0 and with_fault[2, "S"][0] == 0
    return {"dvd_packets": len(p), "bluray_packets": len(q), "debug_replayed_packets": len(p) + len(q),
            "allocation_failure_packets": 6,
            "blu_ray_error_context": {str(i): list(rows[i, "S"]) for i in range(len(q))},
            "context_fields": ["send", "sample_fmt", "rate", "coded_bits", "raw_bits", "channels", "native_mask",
                               "bitrate", "frame_size", "block_align"]}


def encoder_init(clients):
    total = 0
    for codec, layouts, rates in (("dvd", (1, 3, 9, 11), (48000, 96000)), ("bluray", LAYOUTS, BD_RATES.values())):
        for layout in layouts:
            mask = LAYOUTS[layout][1]
            for rate in rates:
                for bits in (16, 24):
                    for requested in (0, 17):
                        st = stream(clients, codec, [], (mask, rate, bits, requested))[-1, "O"]
                        if codec == "dvd" and LAYOUTS[layout][0] * bits * rate > 9800000:
                            assert st[0] < 0
                        elif codec == "dvd" and requested:
                            assert st[0] == 0 and st[8] == requested
                        elif codec == "bluray":
                            assert st[0] == 0 and st[8] == (240 if bits == 16 else 360)
                        total += 1
    return {"stock_matched_opens": total}


def checked_exports(out):
    with tempfile.TemporaryDirectory() as tmp:
        so = Path(tmp) / "framing.dylib" if sys.platform == "darwin" else Path(tmp) / "framing.so"
        subprocess.run([os.environ.get("CC", "cc"), "-dynamiclib" if sys.platform == "darwin" else "-shared",
                        *sorted((out / "link").glob("*.o")), "-o", so], check=True)
        lib = ctypes.CDLL(str(so))
        word = ctypes.c_uint64
        b = ctypes.c_void_p
        sizes = ctypes.c_size_t
        ptr = ctypes.POINTER(word)
        counts = {"dvd_carry_plans": 0, "short_header_refusals": 0, "wire_length_cases": 0, "big_endian_plans": 0, "pending_copies": 0, "short_pending_refusals": 0}
        def bind(name, args, n):
            fn = getattr(lib, "vive_" + name)
            fn.argtypes = args + [ptr] * n
            fn.restype = ctypes.c_bool
            def call(*v):
                outputs = [word(0x12345678) for _ in range(n)]
                ok = fn(*v, *(ctypes.byref(x) for x in outputs))
                return ok, tuple(x.value for x in outputs)
            return call
        receive = bind("dvd_receive", [word] * 4, 6)
        for ch in range(1, 9):
            for bits in (16, 20, 24):
                spb = 1 if bits == 16 or ch == 8 else (4 // ch if ch in (1, 2, 4) else 4)
                block = ch * spb * bits // 8
                for old in range(block):
                    for n in sorted(set([0, 1, block - old, block - 1, block, block * 2 + 1])):
                        ok, (samples, prefix, joined, direct, at, tail) = receive(n, old, block, spb)
                        want = min(n, block - old) if old else 0
                        assert ok and samples == ((old + n) // block) * spb and prefix == want
                        assert joined == (old > 0 and old + want == block)
                        assert (direct, tail) == divmod(n - want, block) and at == want + direct * block
                        counts["dvd_carry_plans"] += 1
        preserve = bind("dvd_preserve", [b, sizes, b, sizes, word], 1)
        for n in (1, 9, 10, 11, 69, 83):
            source = ctypes.create_string_buffer(bytes(range(n)))
            for offset in (0, 1, 96 - n):
                pending = ctypes.create_string_buffer(b"\xab" * 96)
                ok, _ = preserve(source, n, pending, offset + n - 1, offset)
                assert not ok and pending.raw[:96] == b"\xab" * 96
                counts["short_pending_refusals"] += 1
                ok, (saved,) = preserve(source, n, pending, 96, offset)
                assert ok and saved == offset + n
                assert pending.raw[:96] == b"\xab" * offset + bytes(range(n)) + b"\xab" * (96 - saved)
                counts["pending_copies"] += 1
        bd = bind("bd_header", [b, sizes, word], 9)
        dvd = bind("dvd_header", [b, sizes, word], 8)
        for fn, width in ((dvd, 3), (bd, 4)):
            packet = ctypes.create_string_buffer(b"\x55" * width)
            for n in range(width):
                ok, fields = fn(packet, n, 0)
                assert not ok and all(x == 0x12345678 for x in fields)
                counts["short_header_refusals"] += 1
        write = bind("bd_send", [b, sizes, word, word], 2)
        for n in (0, 1, 32767, 32768, 65535, 65536):
            header = ctypes.create_string_buffer(b"\xab" * 6)
            ok, (size, layout) = write(ctypes.byref(header, 1), 4, 0x3140, n)
            assert ok and size == 4 * n + 4 and layout == 3
            assert header.raw[:6] == b"\xab" + struct.pack(">HH", (4 * n) & 65535, 0x3140) + b"\xab"
            counts["wire_length_cases"] += 1
        for layout, (ch, _) in LAYOUTS.items():
            for bits in (16, 24):
                src = payload.bd_packet(payload.values(ch * 2, bits, 99), bits, layout, 48000) + b"\xff"
                c = ctypes.create_string_buffer(src)
                for big in (0, 1):
                    ok, fields = bd(c, len(src), big)
                    assert ok and fields[0] == 3 and fields[6] == 2 and fields[7] == len(src) - 5
                    direct = big and bits == 16 and layout in (3, 6, 7)
                    assert fields[8] == fields[7] + int(direct)
                    counts["big_endian_plans"] += int(big)
        return counts


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--results", type=Path)
    a = ap.parse_args()
    out = a.out.resolve()
    clients = [state_client(out / mode) for mode in ("stock", "vive")]
    with tempfile.TemporaryDirectory() as tmp:
        result = Path(tmp) / "baseline.json"
        subprocess.run([sys.executable, HERE.parent / "check.py", "--out", out, "--probe-stock-short",
                        "--results", result], stdout=subprocess.DEVNULL, check=True)
        baseline = json.loads(result.read_text())
    imports = {}
    for obj, names in (("pcm-dvd", ["dvd_header", "dvd_receive", "dvd_preserve"]), ("pcm-dvdenc", ["dvd_config", "dvd_send"]),
                       ("pcm-bluray", ["bd_header"]), ("pcm-blurayenc", ["bd_config", "bd_send"])):
        symbols = subprocess.check_output(["nm", "-u", out / "vive/libavcodec" / (obj + ".o")], text=True)
        assert all("vive_" + n in symbols for n in names)
        imports[obj] = ["vive_" + n for n in names]
    result = dict(ffmpeg_revision=payload.PIN, host=platform.platform(), baseline_public=baseline["public_avcodec"],
                  baseline_spans=baseline["exports"], zero_block_dvd_frame=baseline["zero_block_dvd_frame"],
                  registered_framing_imports=imports, dvd_headers=dvd_matrix(clients), bluray_headers=bd_matrix(clients),
                  recovery_streams=recovery(clients), encoder_contexts=encoder_init(clients), exports=checked_exports(out))
    data = json.dumps(result, indent=2) + "\n"
    if a.results:
        a.results.write_text(data)
    print(data, end="")


if __name__ == "__main__":
    main()
