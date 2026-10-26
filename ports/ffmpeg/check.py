"""Compare the Vive audio CLI with the pinned FFmpeg CLI, byte for byte."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixtures import (CODEC, CODE_DOMAIN, PCM_DOMAIN, RAW, REFERENCE, RELEASE, REVISION, VIVE,
                      chunks, command, compare_bytes, execute, format_fields, reference_wav,
                      riff, verify_reference)
from wav_checks import check_wav_edges

FATE = ("fate-lavf-al", "fate-lavf-ul", "fate-lavf-wav")


def extensible(tag, bits, *, valid=None, mask=3, suffix=None):
    guid = struct.pack("<I", tag) + (suffix or bytes.fromhex("00 00 10 00 80 00 00 aa 00 38 9b 71"))
    return (format_fields(65534, 2, 96000, bits) +
            struct.pack("<HHI", 22, bits if valid is None else valid, mask) + guid)


def malformed():
    fmt, data = format_fields(), b"\x01\x02"
    ck = [(b"fmt ", fmt), (b"data", data)]
    valid = riff(ck)
    yield "wrong RIFF magic", b"FAIL" + valid[4:]
    yield "wrong form", valid[:8] + b"AVI " + valid[12:]
    yield "short RIFF header", valid[:11]
    yield "RIFF size exceeds input", valid[:-1]
    yield "chunk exceeds RIFF", valid[:40] + struct.pack("<I", 0x7fffffff) + valid[44:]
    missing_pad = riff(ck + [(b"JUNK", b"x")])[:-1]
    yield "missing odd chunk pad", missing_pad[:4] + struct.pack("<I", len(missing_pad)-8) + missing_pad[8:]
    yield "missing format", riff([(b"data", data)])
    yield "missing data", riff([(b"fmt ", fmt)])
    yield "duplicate format", riff([ck[0], *ck])
    yield "duplicate data", riff([*ck, ck[1]])
    yield "incomplete fact frame count", riff([ck[0], (b"fact", b"xx"), ck[1]])
    yield "short format", riff([(b"fmt ", fmt[:15]), (b"data", data)])
    yield "format extension exceeds chunk", riff([(b"fmt ", fmt + b"\x05\x00"), (b"data", data)])
    for label, broken in [
        ("unsupported float", format_fields(tag=3, bits=32)),
        ("unsupported PCM width", format_fields(bits=40)),
        ("unsupported channel count", format_fields(channels=9)),
        ("zero sample rate", format_fields(rate=0)),
        ("block alignment mismatch", fmt[:12] + b"\x01\x00" + fmt[14:]),
        ("byte rate mismatch", fmt[:8] + b"\x01\x00\x00\x00" + fmt[12:]),
        ("extensible unknown GUID tail", extensible(7, 8, suffix=bytes(12))),
        ("extensible invalid precision", extensible(1, 16, valid=17)),
        ("extensible speaker/channel mismatch", extensible(1, 16, mask=1)),
    ]:
        yield label, riff([(b"fmt ", broken), (b"data", data)])
    yield "partial stereo PCM frame", riff([(b"fmt ", format_fields(channels=2)), (b"data", data)])
    yield "partial stereo mu-law frame", riff([(b"fmt ", format_fields(tag=7, channels=2, bits=8)),
                                              (b"data", b"\x01\x02\x03")])


def compare_wav(label, got, expected, ref, directory, channels, rate, codec, frames):
    # RIFF layout and INFO strings can differ; compare the format, actual encoded
    # data, frame count and the PCM FFmpeg decodes from the finished Vive file.
    actual, oracle = dict(chunks(got)), dict(chunks(expected))
    tag = {"s16le": 1, "alaw": 6, "mulaw": 7}[codec]
    want_fmt = format_fields(tag, channels, rate, 16 if tag == 1 else 8)
    compare_bytes(label + " format", actual[b"fmt "][:16], want_fmt)
    compare_bytes(label + " encoded audio", actual[b"data"], oracle[b"data"])
    if tag != 1:
        compare_bytes(label + " fact frames", actual[b"fact"][:4], struct.pack("<I", frames))
    path = directory / "vive.wav"
    path.write_bytes(got)
    result = execute(command(ref, "ffmpeg", "wav", path, "s16le", "-"))
    ground = execute(command(ref, "ffmpeg", "wav", "-", "s16le", "-"), expected)
    compare_bytes(label + " decoded PCM", result, ground)


def check(args, directory):
    version = verify_reference(args.reference)
    passed, rejection = [], []

    def raw(label, infmt, data, outfmt, *, rate=8000, channels=1, files=False, codec=None):
        outputs = {}
        for binary, impl in [(args.reference, "ffmpeg"), (args.vive, "vive")]:
            if files:
                src, dst = directory / "input", directory / (impl + ".out")
                src.write_bytes(data)
                dst.unlink(missing_ok=True)
                execute(command(binary, impl, infmt, src, outfmt, dst, rate=rate,
                                channels=channels, out_codec=codec))
                result = dst.read_bytes()
            else:
                result = execute(command(binary, impl, infmt, "-", outfmt, "-", rate=rate,
                                         channels=channels, out_codec=codec), data)
            outputs[impl] = result
        compare_bytes(label, outputs["vive"], outputs["ffmpeg"])
        passed.append({"case":label, "input_bytes":len(data), "output_bytes":len(outputs["ffmpeg"])})

    for law in ("mulaw", "alaw"):
        raw(f"{law}: decode all 256 codes", law, CODE_DOMAIN, "s16le")
        raw(f"{law}: encode all 65536 signed samples", "s16le", PCM_DOMAIN, law)
        for compressed in ("mulaw", "alaw"):
            raw(f"{law} to {compressed}: all 256 codes", law, CODE_DOMAIN, compressed)
    raw("PCM identity: all signed samples", "s16le", PCM_DOMAIN, "s16le", files=True)
    raw("raw defaults", "mulaw", CODE_DOMAIN, "s16le", rate=None)
    raw("explicit PCM A-law output codec", "s16le", PCM_DOMAIN, "alaw", files=True, codec=CODEC["alaw"])

    # Use upstream-produced seekable WAVs for every supported law and channel
    # count. Add legal metadata both before format and after the audio chunk.
    for channels in (1, 2):
        rate, frames = (11025 if channels == 1 else 48000), 257
        for infmt in RAW:
            count = frames * channels
            payload = (struct.pack(f"<{count}h", *((i*349+1703) % 65536-32768 for i in range(count)))
                       if infmt == "s16le" else (CODE_DOMAIN * 3)[:count])
            wav = reference_wav(args.reference, directory, infmt, payload, rate=rate, channels=channels)
            source = chunks(wav)
            varied = riff([(b"JUNK", b"odd"), *source[:1], (b"JUNK", b""),
                           *source[1:], (b"JUNK", b"tail!")])
            for outfmt in RAW:
                raw(f"FFmpeg WAV {infmt}/{channels}ch to {outfmt}", "wav", wav, outfmt)
            raw(f"RIFF unknown/odd/following chunks {infmt}/{channels}ch", "wav", varied, "s16le")
            # Test each output codec without relying on container bytes being
            # identical to FFmpeg. Ensure file and pipe output both work.
            out = directory / "reference-out.wav"
            for outfmt in RAW:
                name = f"raw {infmt}/{channels}ch to WAV {outfmt}"
                codec = None if outfmt == "s16le" else CODEC[outfmt]
                execute(command(args.reference, "ffmpeg", infmt, "-", "wav", out, rate=rate,
                                channels=channels, out_codec=codec), payload)
                actual = execute(command(args.vive, "vive", infmt, "-", "wav", "-", rate=rate,
                                         channels=channels, out_codec=codec), payload)
                compare_wav(name, actual, out.read_bytes(), args.reference, directory,
                            channels, rate, outfmt, frames)
                passed.append({"case":name, "input_bytes":len(payload), "output_bytes":len(actual)})

    for name, tag, bits, src in [("s16le", 1, 16, PCM_DOMAIN), ("alaw", 6, 8, CODE_DOMAIN),
                                 ("mulaw", 7, 8, CODE_DOMAIN)]:
        raw(f"WAVEFORMATEXTENSIBLE stereo {name}", "wav",
            riff([(b"fmt ", extensible(tag, bits)), (b"data", src)]), "s16le")
        if tag != 1:
            raw(f"legacy 14-byte {name} format", "wav",
                riff([(b"fmt ", format_fields(tag=tag, bits=8)[:14]), (b"data", src)]), "s16le")
    passed.extend(check_wav_edges(args.reference, args.vive, directory))

    bad = [("wav: " + label, "wav", data, 1) for label, data in malformed()]
    bad += [("raw partial s16 sample", "s16le", b"\x00", 1),
            ("raw partial stereo frame", "alaw", b"\x01\x02\x03", 2)]
    for label, infmt, data, channels in bad:
        observations = {}
        for binary, impl in [(args.vive, "vive"), (args.reference, "ffmpeg")]:
            cmd = command(binary, impl, infmt, "-", "s16le", "-", channels=channels)
            result = subprocess.run(cmd, input=data, capture_output=True)
            observations[impl] = {"exit":result.returncode, "output_bytes":len(result.stdout)}
        if observations["vive"]["exit"] == 0:
            raise AssertionError(f"{label}: Vive accepted input outside its supported format")
        rejection.append({"case":label, **observations})

    return {"reference_revision":REVISION, "reference_version":version[0], "passed":passed,
            "strict_rejections":rejection}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--vive", type=Path, default=VIVE)
    ap.add_argument("--reference", type=Path, default=REFERENCE)
    ap.add_argument("--report", type=Path, help="write byte-comparison and rejection observations as JSON")
    ap.add_argument("--fate", action="store_true", help="also run the pinned FFmpeg build's three relevant upstream FATE tests")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-ffmpeg-check-") as folder:
        result = check(args, Path(folder))
    if args.fate:
        subprocess.run(["make", "-C", args.reference.resolve().parent, "-j3", *FATE], check=True)
        result["upstream_fate"] = list(FATE)
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(f"FFmpeg {RELEASE} @ {REVISION}: {len(result['passed'])} positive comparisons; "
          f"{len(result['strict_rejections'])} strict refusals (FFmpeg behavior recorded separately).")


if __name__ == "__main__":
    main()
