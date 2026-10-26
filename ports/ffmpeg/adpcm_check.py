"""Compare checked IMA WAV blocks with FFmpeg 8.1.1; optionally sanitize the native export."""

import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixtures import chunks, riff, verify_reference
from reference import CACHE, ROOT

HERE = Path(__file__).resolve().parent
CORE = ROOT / "core"
MAX_WORD = (1 << 64) - 1


def run(*args, data=None):
    return subprocess.run(args, input=data, stdout=subprocess.PIPE, check=True).stdout


# The host passes one packet at a time. It does not interpret ADPCM bytes.
DRIVER = r"""
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool vive_decode_ima_wav_block(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_decode_ima_wav_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ima_wav_pcm_bytes(uint64_t, uint64_t, uint64_t, uint64_t *);

int main(int argc, char **argv) {
    if (argc == 5 && !strcmp(argv[1], "size")) {
        uint64_t result = 0xdecafbad;
        bool ok = vive_ima_wav_pcm_bytes(strtoull(argv[2], 0, 10), strtoull(argv[3], 0, 10),
                                        strtoull(argv[4], 0, 10), &result);
        if (!ok && result != 0xdecafbad) return 1;
        printf("%d %llu", ok, (unsigned long long)result);
        return 0;
    }
    if (argc != 6 && argc != 7) return 2;
    size_t length = strtoull(argv[1], 0, 10), block = strtoull(argv[2], 0, 10);
    uint64_t channels = strtoull(argv[3], 0, 10);
    size_t cap = strtoull(argv[4], 0, 10);
    bool bad_last = !strcmp(argv[5], "reject");
    uint8_t *src = malloc(length ? length : 1), *dst = malloc(cap + 2);
    if (!src || !dst || !block || fread(src, 1, length, stdin) != length) return 2;
    size_t pos = 0;
    do {
        size_t n = length - pos < block ? length - pos : block;
        bool expected = !bad_last || pos + n != length;
        uint64_t result = 0xdecafbad;
        memset(dst, 0xa7, cap + 2);
        bool ok = argc == 7 ?
            vive_decode_ima_wav_plane(src + pos, n, dst + 1, cap, channels, strtoull(argv[6], 0, 10), &result) :
            vive_decode_ima_wav_block(src + pos, n, dst + 1, cap, channels, &result);
        if (ok != expected || (ok ? result > cap : result != 0xdecafbad)) return 3;
        if (dst[0] != 0xa7 || dst[cap+1] != 0xa7) return 4;
        for (size_t i = ok ? (size_t)result : 0; i < cap; ++i)
            if (dst[i+1] != 0xa7) return 4;
        if (ok && fwrite(dst + 1, 1, (size_t)result, stdout) != result) return 5;
        pos += n;
    } while (pos < length);
    free(src);
    free(dst);
    return 0;
}
"""


def build(tmp, native, cc, sanitize):
    units = []
    for name in ("decode_ima_wav_block", "decode_ima_wav_plane", "ima_wav_pcm_bytes"):
        path = tmp / (name + ".c")
        path.write_bytes(run(native, "export", HERE / "adpcm_ima.vive", name, "vive_" + name))
        units.append(path)
    driver = tmp / "driver.c"
    driver.write_text(DRIVER)
    tool = tmp / "test"
    flags = ["-fsanitize=address,undefined", "-fno-omit-frame-pointer"] if sanitize else []
    run(cc, "-std=c11", "-O2", *flags, "-I", CORE / "runtime", *units, driver, "-o", tool)
    return tool


def ffmpeg(ref, *args, data=None):
    return run(ref, "-nostdin", "-hide_banner", "-loglevel", "error", "-y", *args, data=data)


def wave(payload, channels, align):
    frames = 1 + (align - 4 * channels) * 2 // channels
    fmt = struct.pack("<HHIIHHHH", 17, channels, 16000, 16000 * align // frames,
                      align, 4, 2, frames)
    return riff([(b"fmt ", fmt), (b"data", payload)])


def header(sample, index, reserved=0):
    return struct.pack("<hBB", sample, index, reserved)


def check(ref, tool, tmp):
    version = verify_reference(ref)[0]
    cases = []

    def decode(payload, channels, align, cap, bad=False, plane=None):
        return run(tool, str(len(payload)), str(align), str(channels), str(cap),
                   "reject" if bad else "ok", *([] if plane is None else [str(plane)]), data=payload)

    def measure(size, block, channels, expected):
        ok, value = map(int, run(tool, "size", str(size), str(block), str(channels)).split())
        assert (value if ok else None) == expected, (size, block, channels, expected, ok, value)

    def compare(name, data, payload, ch, align, golden=None):
        path = tmp / "source.wav"
        path.write_bytes(data)
        expected = ffmpeg(ref, "-i", path, "-map", "0:a:0", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1")
        if golden is not None:
            assert expected == golden, f"{name}: published test vector and FFmpeg differ"
        cap = 2 * ch + 4 * (align - 4 * ch)
        got = decode(payload, ch, align, cap)
        assert got == expected, f"{name}: {len(got)} native bytes vs {len(expected)} reference bytes"
        for channel in range(ch):
            want = b"".join(expected[i:i + 2] for i in range(2 * channel, len(expected), 2 * ch))
            assert decode(payload, ch, align, cap // ch, plane=channel) == want, (name, channel)
        measure(len(payload), align, ch, len(expected))
        cases.append({"case": name, "input_bytes": len(payload), "pcm_bytes": len(got),
                      "blocks": (len(payload) + align - 1) // align})

    for ch in (1, 2):
        for align in (32, 256):
            frames = 1 + (align - 4 * ch) * 2 // ch
            source = bytearray()
            for i in range(frames * 5):
                for c in range(ch):
                    bits = (i * (30323 + c * 1122) + (i >> 2) * 239 + c * 25791) & 65535
                    source.extend(struct.pack("<H", bits))
            path = tmp / "encoded.wav"
            ffmpeg(ref, "-f", "s16le", "-ar", "16000", "-ac", str(ch), "-i", "pipe:0",
                   "-c:a", "adpcm_ima_wav", "-block_size", str(align), path, data=source)
            container = path.read_bytes()
            fields = dict(chunks(container))
            assert struct.unpack_from("<HH", fields[b"fmt "]) == (17, ch)
            assert struct.unpack_from("<H", fields[b"fmt "], 12)[0] == align
            payload = fields[b"data"]
            assert len(payload) == 5 * align
            compare(f"upstream encoder: {ch}ch {align}-byte blocks", container, payload, ch, align)

        # Each of the 89 initial indices sees every possible first nibble.
        # Different stereo channels and alternating predictors stress order and clipping.
        blocks = []
        for index in range(89):
            for code in range(16):
                heads, groups = [], []
                for c in range(ch):
                    heads.append(header((32760, -32761, 0, 1731)[(index + code + c) % 4],
                                        index if not c else 88 - index, 0x51 + c))
                    nibbles = [(code + (5 if c else 0) + j * 7) & 15 for j in range(8)]
                    groups.append(bytes(lo | hi << 4 for lo, hi in zip(nibbles[::2], nibbles[1::2])))
                blocks.append(b"".join(heads + groups))
        payload = b"".join(blocks)
        compare(f"89 indices x 16 first codes: {ch}ch", wave(payload, ch, 8 * ch), payload, ch, 8 * ch)

        # An ordinary final packet may be short, including just its predictors.
        full = (header(-13, 5) * ch) + bytes(range(12 * ch))
        for tail in ((header(87, 31) * ch), (header(87, 31) * ch) + bytes(range(4 * ch))):
            payload = full + tail
            compare(f"short final packet {len(tail)}: {ch}ch", wave(payload, ch, len(full)),
                    payload, ch, len(full))

    # At step 7 the independent shifts round to 0, 1 and 3. The next
    # nibble changes the quantizer; reducing it to one multiply does not match.
    packet = header(0, 0) + bytes.fromhex("2174b8f0")
    anchor = (0, 1, 4, 11, 27, 25, 11, 13, -12)
    compare("low nibble first, small-step rounding", wave(packet, 1, 8), packet, 1, 8,
            struct.pack("<9h", *anchor))
    stereo = header(0, 0) + header(-32768, 88) + packet[4:] + b"\xff" * 4
    interleaved = [v for a in anchor for v in (a, -32768)]
    compare("stereo packing and negative saturation", wave(stereo, 2, 16), stereo, 2, 16,
            struct.pack("<18h", *interleaved))

    bad = [
        (b"", 1, 8, 18), (b"\0" * 3, 1, 8, 18), (b"\0" * 7, 2, 16, 36),
        (packet[:-1], 1, 8, 18), (stereo[:-1], 2, 16, 36),
        (packet, 0, 8, 18), (packet, 3, 8, 18),
        (header(0, 89) + packet[4:], 1, 8, 18),
        (header(0, 0) + header(0, 255) + stereo[8:], 2, 16, 36),
        (packet, 1, 8, 17), (stereo, 2, 16, 35), (header(17, 0), 1, 4, 1),
    ]
    for payload, ch, align, cap in bad:
        assert not decode(payload, ch, align, cap, True)
    plane_bad = [(stereo, 2, 16, 18, 2), (stereo, 2, 16, 17, 0),
                 (stereo[:6] + bytes([89]) + stereo[7:], 2, 16, 18, 0)]
    for payload, ch, align, cap, channel in plane_bad:
        assert not decode(payload, ch, align, cap, True, plane=channel)
    # An invalid later block must not affect a previously completed one.
    assert decode(packet + header(0, 89), 1, 8, 18, True) == struct.pack("<9h", *anchor)

    for ch in (1, 2):
        for block in (4 * ch, 12 * ch, 32, 256):
            for size in (0, 4 * ch, block, 3 * block, 3 * block + 4 * ch):
                blocks = (size + block - 1) // block
                measure(size, block, ch, 2 * ch * blocks + 4 * (size - 4 * ch * blocks))
            measure(block - 1, block, ch, None)
        measure(0, 0, ch, None)
        measure(4 * ch, 4 * ch + 1, ch, None)
        measure(MAX_WORD & -(4 * ch), 4 * ch, ch, (MAX_WORD & -(4 * ch)) // 2)
        measure(MAX_WORD & -(4 * ch), 256, ch, None)
    measure(32, 32, 0, None)
    measure(32, 32, 3, None)
    return {"reference": version, "cases": cases, "checked_refusals": len(bad) + len(plane_bad) + 1}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path, default=CACHE / "build/ffmpeg")
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-ima-") as temp:
        tmp = Path(temp)
        report = check(args.reference.resolve(), build(tmp, args.native_c.resolve(), args.cc, args.sanitize), tmp)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    blocks = sum(row["blocks"] for row in report["cases"])
    print(f"IMA WAV: {blocks} blocks match {report['reference']}; "
          f"{report['checked_refusals']} refusal/rollback cases passed.")


if __name__ == "__main__":
    main()
