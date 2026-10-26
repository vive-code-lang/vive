"""Check FFmpeg's registered signed big-endian 24-bit PCM encoder and decoder."""
import argparse
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import wave

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from fixtures import compare_bytes, execute, verify_reference
from reference import CACHE, REVISION

OUT = CACHE / "vive-pcm24-substitution"
FATE = ("fate-acodec-pcm-s24be", "fate-seek-acodec-pcm-s24be")
EXPORTS = {"vive_decode_s24be", "vive_encode_s24be"}


def raw(ffmpeg, source_fmt, dest_fmt, channels, source, dest, strict=False):
    return [ffmpeg, "-nostdin", "-v", "error", "-y", *(["-xerror"] if strict else []),
            "-threads", "1", "-filter_threads", "1", "-f", source_fmt, "-ar", "48000",
            "-ac", str(channels), "-c:a", "pcm_" + source_fmt, "-i", source, "-map", "0:a:0",
            "-threads", "1", "-c:a", "pcm_" + dest_fmt, "-f", dest_fmt, dest]


def all_codes(builds, temp):
    # One high-byte slab at a time, in wire order. Every 24-bit word occurs
    # exactly once. Each slab includes every possible discarded S32 low byte.
    mid = bytes(i for i in range(256) for _ in range(256))
    low = bytes(range(256)) * 256
    packed, aligned, dirty = (temp / name for name in ("all.s24be", "aligned.s32le", "lowbits.s32le"))
    with packed.open("wb") as p, aligned.open("wb") as a, dirty.open("wb") as d:
        wire, word = bytearray(3*65536), bytearray(4*65536)
        wire[1::3], wire[2::3] = mid, low
        word[1::4], word[2::4] = low, mid
        for i in range(256):
            high = bytes([i]) * 65536
            wire[0::3] = word[3::4] = high
            p.write(wire)
            word[0::4] = bytes(65536)
            a.write(word)
            word[0::4] = low
            d.write(word)
    for build in builds:
        for src_fmt, dst_fmt, source, expected in (("s24be", "s32le", packed, aligned),
                                                  ("s32le", "s24be", dirty, packed)):
            out = temp / "converted.raw"
            execute(raw(build / "ffmpeg", src_fmt, dst_fmt, 1, source, out, strict=True))
            subprocess.run(["cmp", expected, out], check=True)
    return {"channels": 1, "unique_codes_per_direction": 1 << 24, "s24be_bytes": packed.stat().st_size,
            "s32le_bytes": aligned.stat().st_size, "encoder_low_byte_values": 256}


def pipes(builds):
    # Distinct consecutive words expose swaps between interleaved channels.
    codes = (0, 1, 0x7ffffe, 0x7fffff, 0x800000, 0x800001,
             0xfffffe, 0xffffff, 0x123456, 0xabcdef, 0x13579b, 0x2468ac)
    packed = b"".join(code.to_bytes(3, "big") for _ in range(256) for code in codes)
    aligned = b"".join((code << 8).to_bytes(4, "little") for _ in range(256) for code in codes)
    dirty = b"".join(((code << 8) | low).to_bytes(4, "little") for low in range(256) for code in codes)
    tails = []
    for ch in (1, 2, 6):
        for build in builds:
            for infmt, outfmt, data, want in (("s24be", "s32le", packed, aligned),
                                               ("s32le", "s24be", dirty, packed)):
                out = execute(raw(build / "ffmpeg", infmt, outfmt, ch, "pipe:0", "pipe:1", True), data)
                compare_bytes(f"{ch}-channel {infmt} pipe", out, want)
        stride = ch*3
        for n in (stride - 1, stride, stride + 1, 2*stride - 1):
            for strict in (False, True):
                states = []
                for build in builds:
                    cmd = raw(build / "ffmpeg", "s24be", "s32le", ch, "pipe:0", "pipe:1", strict)
                    r = subprocess.run(cmd, input=packed[:n], capture_output=True)
                    compare_bytes("complete prefix frames", r.stdout, aligned[:(n//stride)*ch*4])
                    invalid = b"Invalid PCM packet" in r.stderr
                    assert invalid == bool(n % stride)
                    assert (r.returncode != 0) == (n < stride or (strict and invalid))
                    states.append((r.returncode, invalid, len(r.stdout)))
                assert states[0] == states[1], (ch, n, states)
                code, invalid, published = states[0]
                tails.append({"channels": ch, "input_bytes": n, "xerror": strict, "exit": code,
                              "invalid_packet_reported": invalid, "s32le_output_bytes": published})
    return {"channels": [1, 2, 6], "interleaved_sample_values_per_layout": len(packed)//3,
            "boundary_codes": list(codes), "low_bytes_per_code": 256, "partial_packets": tails}


def api(build, temp, name):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    exe = temp / ("pcm24-api-" + name)
    cmd = [*shlex.split(config["CC"]), "-O2", "-std=c11", "-I", build / "src", "-I", build,
           HERE / "pcm24_api.c", build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
           "-L" + str(build.parent / "link")]
    for lib in ("avcodec", "avutil"):
        cmd.extend(shlex.split(config["EXTRALIBS-" + lib]))
    subprocess.run([*cmd, "-o", exe], check=True)
    return [[int(item) for item in line.split()] for line in execute([exe]).decode().splitlines()]


def check_build(build, patched):
    version = verify_reference(build / "ffmpeg")[0]
    obj = build / "libavcodec/pcm.o"
    symbols = {line.split()[-1].lstrip("_") for line in execute(["nm", "-u", obj]).decode().splitlines()
               if line.split()}
    refs = EXPORTS & symbols
    assert refs == (EXPORTS if patched else set()), refs
    subprocess.run(["make", "-j2", *FATE, "KEEP_FILES=1"], cwd=build, check=True)
    fate = {}
    for target in FATE:
        name = target.removeprefix("fate-")
        rep = (build / "tests/data/fate" / (name + ".rep")).read_text().strip()
        assert rep.startswith(name + ":0:"), rep
        fate[target] = rep
    return {"ffmpeg": version, "pcm_object_undefined_vive_symbols": sorted(refs), "fate": fate,
            "file_bytes": {"pcm.o": obj.stat().st_size, "ffmpeg": (build / "ffmpeg").stat().st_size,
                           "ffprobe": (build / "ffprobe").stat().st_size}}


def mov(stock, vive):
    relative = Path("tests/data/fate/acodec-pcm-s24be.mov")
    source = stock / relative
    compare_bytes("upstream MOV output", (vive / relative).read_bytes(), source.read_bytes())
    with wave.open(str(stock / "tests/data/asynth-44100-2.wav"), "rb") as wav:
        assert (wav.getsampwidth(), wav.getnchannels(), wav.getframerate()) == (2, 2, 44100)
        samples = wav.readframes(wav.getnframes())
    want = bytearray(2 * len(samples))
    want[2::4], want[3::4] = samples[0::2], samples[1::2]
    observations = []
    for build in (stock, vive):
        out = execute([build / "ffmpeg", "-nostdin", "-v", "error", "-xerror", "-threads", "1",
                       "-i", build / relative, "-c:a", "pcm_s32le", "-f", "s32le", "pipe:1"])
        compare_bytes("MOV decoded S32 matches the generated WAV source", out, want)
        fields = ("stream=codec_name,sample_rate,channels,sample_fmt,time_base,bits_per_raw_sample:"
                  "stream_disposition=:stream_tags=:packet=pts,dts,duration,size,pos,flags")
        record = json.loads(execute([build / "ffprobe", "-v", "error", "-show_packets", "-show_streams",
                                     "-show_entries", fields, "-of", "json", build / relative]))
        observations.append(record)
    assert observations[0] == observations[1]
    packets = observations[0]["packets"]
    total = sum(p["duration"] for p in packets)
    assert len(want) == total * 2 * 4 and sum(int(p["size"]) for p in packets) == total * 2 * 3
    return {"bytes": source.stat().st_size, "streams": observations[0]["streams"], "packets": len(packets),
            "sample_frames": total, "decoded_s32le_bytes": len(want), "first_packet": packets[0],
            "last_packet": packets[-1]}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock-build", type=Path, default=OUT / "stock")
    p.add_argument("--vive-build", type=Path, default=OUT / "vive")
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    stock, vive = args.stock_build.resolve(), args.vive_build.resolve()
    report = {"ffmpeg_revision": REVISION, "stock": check_build(stock, False), "vive": check_build(vive, True),
              "fate_mov": mov(stock, vive)}
    with tempfile.TemporaryDirectory(prefix="vive-pcm24-") as tmp:
        temp = Path(tmp)
        report["domain"] = all_codes((stock, vive), temp)
        report["raw_pipes"] = pipes((stock, vive))
        stock_calls, vive_calls = api(stock, temp, "stock"), api(vive, temp, "vive")
        assert stock_calls == vive_calls
        report["decoder_api"] = {"columns": ["channels", "packet_bytes", "send_result", "first_receive_result",
                                             "published_sample_frames", "terminal_receive_result"], "rows": stock_calls}
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Both FFmpeg builds passed the full 24-bit domain, two FATE targets and {len(stock_calls)} "
          "public decoder packet cases.")


if __name__ == "__main__":
    main()
