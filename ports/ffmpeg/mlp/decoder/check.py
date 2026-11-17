"""Compare public MLP/TrueHD decoding against the pinned FFmpeg tools and libraries."""
import argparse
import json
from pathlib import Path
import platform
import re
import shlex
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FATE = ("lossless-meridianaudio", "truehd-5.1", "truehd-5.1-downmix-2.0",
        "truehd-mono1726", "truehd-core-bsf")
MEDIA = {
    "lossless-audio/luckynight-partial.mlp": ("-", "FL+FR"),
    "lossless-audio/truehd_5.1.raw": ("-", "FL+FR", "5.0(side)", "5.1(side)"),
    "truehd/ticket-1726-monocut.thd": ("-", "mono"),
    "truehd/atmos.thd": ("-", "FL+FR", "5.1(side)", "downmix"),
    "truehd/spdifenc-branch-padding.thd": ("-",),
}
OPEN, FLUSH, REFUSE = (struct.pack("<I", (1 << 32) - i) for i in (1, 2, 3))


def command(args, **kwargs):
    return subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kwargs)


def same(left, right, label):
    if left != right:
        raise AssertionError(label)


def compile_client(root, mode, work, cc):
    build = root / mode
    config = dict(line.split("=", 1) for line in (build/"ffbuild/config.mak").read_text().splitlines()
                  if "=" in line)
    libraries = [build/"libavcodec/libavcodec.a", build/"libavutil/libavutil.a", "-L" + str(root/"link")]
    for name in ("avcodec", "avutil"):
        libraries.extend(shlex.split(config["EXTRALIBS-" + name]))
    client = work / ("packet-" + mode)
    subprocess.run([cc, "-std=c11", "-I", build, "-I", (build/"src").resolve(),
                    HERE/"client.c", *libraries, "-o", client], check=True)
    return client


def packets(data):
    offset = 0
    result = []
    while offset + 4 <= len(data):
        length = (int.from_bytes(data[offset:offset+2], "big") & 4095) * 2
        if length < 4 or offset + length > len(data):
            break
        result.append(data[offset:offset+length])
        offset += length
    return result


def packet(frame):
    return struct.pack("<I", len(frame)) + frame


def sequences(frames):
    # Reopen, flush, reject a host allocation, then recover at the next major sync.
    major_at = next(i for i, frame in enumerate(frames) if frame[4:7] == b"\xf8\x72\x6f")
    stream = frames[major_at:]
    major = stream[0]
    follow = b"".join(map(packet, stream[1:5]))
    warm = packet(major) + follow
    yield OPEN + b"".join(map(packet, stream[:80]))
    yield OPEN + warm + FLUSH + follow + warm
    yield OPEN + REFUSE + warm + warm
    # Preserve the original next packet after each damaged header or coded block.
    # This exposes persistent changes in channel assignments and predictor state.
    for frame in stream[:8]:
        for at in sorted({0, 1, 3, 4, 5, 7, 10, 13, 18, 25, 31, 37,
                          len(frame)//3, len(frame)//2, len(frame)-3, len(frame)-1}):
            if 0 <= at < len(frame):
                for mask in (1, 128):
                    changed = bytearray(frame)
                    changed[at] ^= mask
                    yield OPEN + warm + packet(changed) + follow
        for n in sorted({1, 3, len(frame)//2, len(frame)-1}):
            yield OPEN + warm + packet(frame[:n]) + follow


def normalize(text):
    return re.sub(rb" @ 0x[0-9a-f]+", b"", text)


def matrix_packet(stock, layout, channels, retained):
    """Keep the stock major/restart headers and author one uncompressed 40-sample block."""
    donor = command([stock, "-v", "error", "-f", "s16le", "-ar", "48000", "-channel_layout", layout,
                     "-i", "pipe:0", "-strict", "experimental", "-c:a", "mlp", "-f", "mlp", "pipe:1"],
                    input=bytes(8192*channels*2), check=True).stdout
    assert donor[4:8] == bytes.fromhex("f8726fbb")
    # Two block flags, 113 fixed restart bits, channel assignments and CRC8.
    restart = "".join(f"{b:08b}" for b in donor[34:64])[:123 + 6*channels]
    assert restart[:15] == "11" + f"{0x18f5:013b}" and int(restart[40:44], 2) + 1 == channels
    # One matrix writes channel zero. In the first unit it includes a channel
    # beyond the narrower unit's coded channels and its two generated noise lanes.
    fields = [(1, 1), (0xc0, 8), (1, 1), (40, 9), (1, 1), (1, 4),
              (0, 4), (0, 4), (0, 1)]
    for ch in range(channels + 2):
        fields.extend([(1, 1), (1, 2)] if ch in (0, retained) else [(0, 1)])
    fields += [(0, channels)]
    fields += [(0x800000 + (ch+1)*0x10000, 24) for _ in range(40) for ch in range(channels)]
    bits = restart + "".join(f"{v:0{w}b}" for v,w in fields) + "1"
    bits += "0" * (-len(bits) % 16)
    payload = int(bits, 2).to_bytes(len(bits)//8, "big")
    sub = (len(payload)//2).to_bytes(2, "big")
    header = bytearray((17 + len(payload)//2).to_bytes(2, "big") + donor[2:4])
    parity = 0
    for octet in header + sub:
        parity ^= octet
    header[0] |= (15 ^ (parity & 15) ^ (parity >> 4)) << 4
    return bytes(header) + donor[4:32] + sub + payload


def matrix_transitions(stock, clients):
    modes = [("native", []), ("scalar", ["0"])]
    if platform.machine().lower() in ("x86_64", "amd64"):
        modes += [("mmx", ["mmx"]), ("sse4.1", ["mmx+sse4.1"]),
                  ("avx2+bmi2", ["mmx+avx2+bmi2"])]
    rows = []
    for before, after in ((("quad", 4), ("mono", 1)), (("5.1", 6), ("3.0", 3))):
        retained = after[1] + 2
        wide = packet(matrix_packet(stock, *before, retained))
        narrow = packet(matrix_packet(stock, *after, retained))
        script = OPEN + wide + narrow + OPEN + narrow
        for mode, flags in modes:
            a, b = (command([client, "mlp", "-", *flags], input=script, check=True) for client in clients)
            same(a.stdout, b.stdout, (before, after, mode, "matrix transition PCM"))
            same(normalize(a.stderr), normalize(b.stderr), (before, after, mode, "diagnostics"))
            assert a.stdout.count(b"send 0 ") == 3, (before, after, mode, a.stdout[:120])
            assert a.stderr == b"group 1\ngroup 2\n", (before, after, mode, a.stderr)
            first = [struct.unpack_from("<h", a.stdout, m.end())[0]
                     for m in re.finditer(rb"frame [^\n]+\n", a.stdout)]
            mixed = 256 * (2 + retained)
            assert first[0] == mixed and first[2] == 256 and first[1] in (256, mixed)
            if mode in ("scalar", "mmx"):
                assert first[1] == 256
            rows.append(dict(before=before[0], after=after[0], dispatch=mode, first_samples=first))
    return rows


def generated(root):
    layouts = {
        "mlp": (("mono", 1), ("stereo", 2), ("3.0(back)", 3), ("quad", 4), ("2.1", 3),
                ("3.0", 3), ("4.0", 4), ("5.0", 5), ("3.1", 4), ("4.1", 5), ("5.1", 6)),
        "truehd": (("mono", 1), ("stereo", 2), ("2.1", 3), ("3.0", 3), ("3.1", 4),
                   ("4.0", 4), ("4.1", 5), ("5.0(side)", 5), ("5.1(side)", 6)),
    }
    rows = []
    for codec, presentations in layouts.items():
        for index, (layout, channels) in enumerate(presentations):
            rate = (44100, 48000, 88200, 96000, 176400, 192000)[index % 6]
            width = 16 if index % 2 == 0 else 24
            samples = 40 * (1 << (index % 6 // 2)) * 24
            mask = (1 << width) - 1
            pcm = bytearray()
            for i in range(samples):
                for ch in range(channels):
                    # A correlated ramp, followed by independent quadratic channels.
                    value = (i * 97 + ch * 7541 + (i * i * (ch + 1) if i % 400 >= 200 else 0)) & mask
                    pcm.extend((value << (8 if width == 24 else 0)).to_bytes(4 if width == 24 else 2, "little"))
            format = "s32le" if width == 24 else "s16le"
            encoded = command([root/"stock/ffmpeg", "-v", "error", "-f", format,
                               "-ar", str(rate), "-channel_layout", layout, "-i", "pipe:0",
                               "-c:a", codec, "-strict", "experimental", "-flags", "+bitexact",
                               "-f", codec, "pipe:1"], input=pcm, check=True).stdout
            decode = ["-v", "error", "-f", codec, "-i", "pipe:0", "-f", format, "pipe:1"]
            runs = [command([root/mode/"ffmpeg", *decode], input=encoded, check=True)
                    for mode in ("stock", "vive")]
            same(runs[0].stdout, runs[1].stdout, (codec, layout, rate, width, "decoder"))
            same(runs[0].stdout, pcm, (codec, layout, rate, width, "input"))
            rows.append(dict(codec=codec, layout=layout, rate=rate, bits=width, samples=samples,
                             packet_bytes=len(encoded), pcm_bytes=len(pcm)))
    return rows


def check(args):
    root, samples = args.out.resolve(), args.samples.resolve()
    modes = ("stock", "vive")
    report = {"fate": {}, "media": [], "packets": []}
    with tempfile.TemporaryDirectory(dir=args.scratch) as temp:
        work = Path(temp)
        clients = [compile_client(root, name, work, args.cc) for name in modes]
        report["matrix_transitions"] = matrix_transitions(root/"stock/ffmpeg", clients)
        for mode in modes:
            subprocess.run(["make", "-j", str(len(FATE)), "SAMPLES=" + str(samples),
                            *("fate-" + name for name in FATE)], cwd=root/mode, check=True)
            results = [(root/mode/"tests/data/fate"/(name+".rep")).read_text().split(":", 2)[1] for name in FATE]
            same(results, ["0"] * len(FATE), mode)
            report["fate"][mode] = dict(zip(FATE, map(int, results)))
        for name, layouts in MEDIA.items():
            path = samples/name
            codec = "mlp" if path.suffix == ".mlp" else "truehd"
            frames = packets(path.read_bytes())
            for layout in layouts:
                options = [] if layout == "-" else ["-downmix", layout]
                runs = [command([root/mode/"ffmpeg", "-loglevel", "warning", "-f", codec,
                                 *options, "-i", path, "-f", "s32le", "pipe:1"]) for mode in modes]
                a, b = runs
                same((a.returncode, a.stdout, normalize(a.stderr)),
                     (b.returncode, b.stdout, normalize(b.stderr)), (name, layout, "PCM or diagnostics"))
                report["media"].append(dict(file=name, layout=layout, status=a.returncode, pcm_bytes=len(a.stdout)))
            cases = list(sequences(frames))
            script = b"".join(cases)
            runs = [command([client, codec, "-"], input=script, check=True) for client in clients]
            a, b = runs
            for key in ("stdout", "stderr"):
                left, right = (getattr(run, key) for run in runs)
                if left != right:
                    if args.scratch:
                        for mode, trace in zip(modes, (left, right)):
                            (args.scratch/(path.name+"-"+mode+"."+key)).write_bytes(trace)
                    left_groups, right_groups = (re.split(rb"group \d+\n", t)[1:] for t in (left, right))
                    differing = [i + 1 for i, (x, y) in enumerate(zip(left_groups, right_groups)) if x != y]
                    raise AssertionError((name, key, differing))
            report["packets"].append(dict(file=name, groups=len(cases), packet_calls=a.stdout.count(b"send "),
                                          frame_bytes=len(a.stdout), diagnostic_bytes=len(a.stderr)))
    report["generated"] = generated(root)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--samples", type=Path, required=True)
    parser.add_argument("--scratch", type=Path)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    if args.scratch:
        args.scratch.mkdir(parents=True, exist_ok=True)
    result = check(args)
    text = json.dumps(result, indent=2) + "\n"
    if args.report:
        args.report.write_text(text)
    print(text, end="")
