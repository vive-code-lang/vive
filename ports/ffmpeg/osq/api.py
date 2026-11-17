"""Exercise OSQ AVCodec and AVFormat clients against matching registered builds."""
import argparse
from collections import Counter
import errno
import json
import os
from pathlib import Path
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fixtures import Bits, authored, wave_file


def clients(pair, temp, cc):
    result = []
    for mode in ("stock", "vive"):
        build = pair / mode
        config = dict(s.split("=", 1) for s in (build / "ffbuild/config.mak").read_text().splitlines()
                      if "=" in s and not s.startswith("#"))
        libraries = ("avformat", "avcodec", "avutil")
        exe = temp / mode
        subprocess.run([cc, "-O2", "-std=c11", "-I", build, "-I", build / "src",
                        HERE / "client.c", *(build / ("lib" + lib) / ("lib" + lib + ".a") for lib in libraries),
                        "-L" + str(pair / "link"), *(s for lib in libraries for s in
                        shlex.split(config["EXTRALIBS-" + lib])), "-o", exe], check=True)
        result.append(exe)
    return result


def check(pair, samples, temp, cc):
    executables = clients(pair, temp, cc)
    reports = {}
    stream, extra, data = (temp / s for s in ("sample.osq", "extradata", "coded"))

    def compare(name, op, inputs, options, env=None):
        runs = []
        for exe in executables:
            output = temp / (exe.name + ".out")
            res = subprocess.run([exe, op, *inputs, output, *map(str, options)], capture_output=True,
                                 check=True, env=os.environ | (env or {}))
            runs.append((res.stdout.decode().splitlines(), res.stderr.decode(), output.read_bytes()))
        (trace, warnings, payload), other = runs
        if trace != other[0]:
            delta = next((i for i, (a, b) in enumerate(zip(trace, other[0])) if a != b),
                         min(len(trace), len(other[0])))
            raise ValueError((name, "events", delta, trace[delta:delta+3], other[0][delta:delta+3]))
        if warnings != other[1]:
            raise ValueError((name, "warnings", warnings, other[1]))
        if payload != other[2]:
            at = next((i for i, (a, b) in enumerate(zip(payload, other[2])) if a != b),
                      min(len(payload), len(other[2])))
            raise ValueError((name, "byte mismatch", at, len(payload), len(other[2])))
        frames = [l.split() for l in trace if l.startswith("frame ")]
        packets = [l.split() for l in trace if l.startswith("packet ")]
        reports[name] = dict(events=len(trace), frames=len(frames), samples=sum(int(f[1]) for f in frames),
                             packets=len(packets), payload_bytes=len(payload), warnings=dict(Counter(warnings.splitlines())),
                             open_status=next(int(l.split()[1]) for l in trace if l.startswith("open ")))
        if frames:
            reports[name]["first_frame"] = frames[0][1:]
            reports[name]["last_frame"] = frames[-1][1:]
        if packets:
            reports[name]["first_packet"] = packets[0][1:]
            reports[name]["last_packet"] = packets[-1][1:]
        return trace, warnings, payload

    wire, original = authored(16, 2, 6, 2, frames=75)
    info = wire[8:56]
    marker = wire.index(b"data", 56)
    coded = wire[marker + 8:]
    for label, chunks in (("none", ()), ("odd-chunks", ((b"JUNK", b"123"), (b"LIST", b"entry"))),
                          ("large-skip", ((b"JUNK", bytes(9000)), (b"PAD ", b"xy")))):
        stream.write_bytes(wave_file(info, coded, chunks))
        for size, seek in ((1, 0), (13, 1), (4096, 0), (4096, 1)):
            name = f"demux-{label}-{size}-{seek}"
            trace, _, payload = compare(name, "demux", [stream], [size, seek])
            assert trace[0] == "probe osq 100" and reports[name]["open_status"] == 0
            assert payload == coded and reports[name]["packets"] > 0

    for name, file in (("short-extradata", wire[:41]), ("wrong-riff", wire[:56] + b"FAIL" + wire[60:]),
                       ("missing-data", wire[:marker]),
                       ("truncated-chunk", wire[:marker] + b"JUNK" + struct.pack("<I", 511) + b"x")):
        stream.write_bytes(file)
        compare(name, "demux", [stream], [7, 0])
        assert reports[name]["open_status"] < 0

    # av_probe_input_format3 supplies zero padding beyond buf_size. The low
    # byte of the frame size is enough to recognize a 17-byte prefix.
    for n in (16, 17):
        stream.write_bytes(wire[:n])
        name = f"probe-prefix-{n}"
        trace, _, _ = compare(name, "demux", [stream], [1, 0])
        assert (trace[0] == "probe osq 100") == (n == 17) and reports[name]["open_status"] < 0

    # A forced demuxer accepts this descriptor. Autodetection checks the
    # full version word, while avcodec_open2 checks its first byte.
    reserved = info[:1] + b"\xff" + info[2:]
    stream.write_bytes(wave_file(reserved, coded))
    trace, _, payload = compare("forced-format", "demux", [stream], [19, 0])
    assert trace[0].split()[1] != "osq" and reports["forced-format"]["open_status"] == 0 and payload == coded
    extra.write_bytes(reserved)
    data.write_bytes(payload)
    _, _, pcm = compare("codec-version-byte", "decode", [extra, data], [0, "normal"])
    assert pcm == original

    extra.write_bytes(info)
    data.write_bytes(coded)
    for chunk, mode in ((0, "normal"), (1, "normal"), (len(coded), "normal"), (0, "partial"),
                        (len(coded), "mid"), (0, "post-drain"), (0, "deny")):
        name = f"decode-{chunk}-{mode}"
        trace, _, pcm = compare(name, "decode", [extra, data], [chunk, mode])
        assert reports[name]["open_status"] == 0
        if mode in ("normal", "partial", "post-drain"):
            assert pcm == original
        if mode in ("partial", "mid", "post-drain"):
            at = trace.index("flush")
            before = sum(s.startswith("frame ") for s in trace[:at])
            if mode == "partial":
                assert before == 0
            elif mode == "mid":
                assert before == 1
            else:
                assert before > 0 and not any(s.startswith("frame ") for s in trace[at:])
        if mode == "deny":
            assert "allocation refused" in trace and not pcm and any(s.endswith(f" {-errno.ENOMEM}") for s in trace)

    # A caller can deny the compressed-data buffer independently of get_buffer2.
    # The identical stream opens at the next allocation size.
    wide = bytearray(info)
    struct.pack_into("<H", wide, 8, 65535)
    extra.write_bytes(wide)
    data.write_bytes(b"")
    allocation = (65535 * 16 + 1024) * info[3] + 64  # AV_INPUT_BUFFER_PADDING_SIZE
    for label, limit, status in (("refused", allocation - 1, -errno.ENOMEM), ("exact", allocation, 0)):
        name = "decoder-allocation-" + label
        compare(name, "decode", [extra, data], [0, "normal"], {"OSQ_TEST_MAX_ALLOC": str(limit)})
        assert reports[name]["open_status"] == status

    for name, new in (("empty", b""), ("short", info[:-1]), ("version", b"\x02" + info[1:]),
                      ("depth", info[:2] + b"\x0c" + info[3:]), ("channels", info[:3] + b"\x03" + info[4:]),
                      ("sample-rate", info[:4] + bytes(4) + info[8:])):
        extra.write_bytes(new)
        _, warnings, pcm = compare("codec-extra-" + name, "decode", [extra, data], [0, "normal"])
        assert reports["codec-extra-" + name]["open_status"] < 0 and not pcm
        if name == "version":
            assert "Unsupported version" in warnings

    for label, start, length in (("empty-stream", 16, 8), ("zero-block", 8, 2)):
        description = bytearray(info)
        description[start:start+length] = bytes(length)
        extra.write_bytes(description)
        data.write_bytes(coded)
        trace, _, pcm = compare(label, "decode", [extra, data], [0, "deny"])
        assert reports[label]["open_status"] == 0 and "allocation refused" not in trace and not pcm

    extra.write_bytes(info)
    bad = Bits()
    bad.put(0, 3)
    bad.rice(15, 5)
    bad.rice(0, 3)
    data.write_bytes(bad.data + bytes(5))
    _, warnings, pcm = compare("invalid-channel-parameters", "decode", [extra, data], [0, "normal"])
    assert "invalid channel parameters" in warnings and not pcm

    for depth, channels in ((8, 1), (20, 2), (24, 1)):
        file, expected = authored(depth, channels, 4, 3)
        extra.write_bytes(file[8:56])
        data.write_bytes(file[file.index(b"data", 56) + 8:])
        _, _, pcm = compare(f"decode-{depth}-{channels}", "decode", [extra, data], [0, "normal"])
        assert pcm == expected
    official = samples / "lossless-audio/luckynight-partial.osq"
    trace, _, payload = compare("official-nonseekable", "demux", [official], [257, 0])
    header = next(s.split()[-1] for s in trace if s.startswith("stream "))
    extra.write_bytes(bytes.fromhex(header))
    data.write_bytes(payload)
    _, _, pcm = compare("official-mixed-packets", "decode", [extra, data], [0, "normal"])
    assert reports["official-mixed-packets"]["frames"] > 0 and pcm
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="directory containing the stock and vive builds")
    parser.add_argument("--samples", type=Path, required=True, help="official FFmpeg FATE sample tree")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        rows = check(args.out.resolve(), args.samples.resolve(), Path(temp), args.cc)
    if args.report:
        args.report.write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} matching public OSQ scenarios")
