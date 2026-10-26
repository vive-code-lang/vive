"""Probe the registered n8.1.1 PCM_S24BE callbacks and both AV_SAMPLE_FMT_S32 byte orders."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from pcm24_build import CORE, ENTRIES, OUT
from y4m_build import ffmpeg_link
from reference import RELEASE, REVISION

FORMATS = {"decode": ("s24be", "s32le", 3, 4), "encode": ("s32le", "s24be", 4, 3)}


def run(exe, args, data, stage=None, fault=None):
    env = dict(os.environ, VIVE_PCM24_STAGE=stage or "", VIVE_PCM24_FAULT=fault or "")
    return subprocess.run([exe, *args], input=data, capture_output=True, env=env)


def convert(exe, src, dst, channels, data, stage=None, fault=None):
    return run(exe, ["-nostdin", "-v", "error", "-xerror", "-filter_threads", "1", "-threads", "1",
                     "-f", src, "-ar", "8000", "-ac", str(channels), "-i", "pipe:0",
                     "-threads", "1", "-c:a", "pcm_" + dst, "-f", dst, "pipe:1"], data, stage, fault)


def calls(proc):
    return [(label.decode(), int(size), int(cap))
            for line in proc.stderr.splitlines() if line.startswith(b"PCM24-CALL ")
            for _, label, size, cap in [line.split()]]


def oracle(stage, data):
    # FFmpeg exposes S24 in the high bits of S32. Ignore the low input byte
    # when encoding and insert a zero low byte when decoding.
    width = FORMATS[stage][2]
    if stage == "decode":
        return b"".join(b"\x00" + data[i:i+3][::-1] for i in range(0, len(data), width))
    return b"".join(data[i+1:i+4][::-1] for i in range(0, len(data), width))


def registration(build):
    nm = subprocess.check_output(["nm", "-u", build / "libavcodec/pcm.o"], text=True)
    return sorted({line.split()[-1].lstrip("_") for line in nm.splitlines() if line.split()}
                  & {"vive_" + name for name in ENTRIES})


def relink(root, temp):
    build = root / "vive"
    link = ffmpeg_link(build)
    cc = link[0]
    shim = temp / "refusal.o"
    subprocess.run([cc, "-std=c11", "-O3", "-I", HERE, "-c", HERE / "pcm24_refusal.c",
                    "-o", shim], check=True)
    objects = [str(shim)]
    for name in ENTRIES:
        obj = temp / (name + ".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", CORE / "runtime",
                        f"-Dvive_{name}=checked_{name}", "-c", root / "link" / (name + ".c"),
                        "-o", obj], check=True)
        objects.append(str(obj))
    exe = temp / "ffmpeg-pcm24-probe"
    link[link.index("ffmpeg_g")] = str(exe)
    i = link.index("-lvive_pcm24")
    link[i:i+1] = objects
    subprocess.run(link, cwd=build, check=True)
    return exe, cc


def endian_controls(build, tmp, cc):
    report = {}
    for endian in (0, 1):
        exe = tmp / f"endian-{endian}"
        subprocess.run([cc, "-std=c11", "-O2", "-I", HERE, "-I", build, "-I", build / "src",
                        f"-DPCM24_BIGENDIAN={endian}", HERE / "pcm24_endian.c",
                        build.parent / "link/libvive_pcm24.a", "-o", exe], check=True)
        counts = subprocess.check_output([exe], text=True).split()
        report["big" if endian else "little"] = list(map(int, counts))
    return {"harness": "pcm24_endian.c", "sample_counts_per_byte_order": report,
            "complete_buffer_and_canaries": True, "partial_input_bytes_refused": {"encode": [1, 2, 3],
            "decode": [1, 2]}, "one_byte_short_capacity_refused": ["encode", "decode"],
            "checked_refusal_preserved_destination_and_scalar": True}


def codec_controls(root, probe):
    positive, negative = [], []
    for stage, (src, dst, width, out_width) in FORMATS.items():
        for channels in (1, 2):
            n = 13 * channels
            data = bytes((i * 173 + 99) & 255 for i in range(n * width))
            want = oracle(stage, data)
            for exe in (root / "stock/ffmpeg", root / "vive/ffmpeg", probe):
                proc = convert(exe, src, dst, channels, data)
                assert proc.returncode == 0 and proc.stdout == want, (exe, stage, channels, proc.stderr)
            seen = calls(proc)
            assert (stage, n * width, n * out_width) in seen and all(x[0] == stage for x in seen), seen
            positive.append({"stage": stage, "channels": channels, "samples_per_channel": 13,
                             "instrumented_calls": seen, "output_bytes": len(want)})
            for fault in ("refuse", "short"):
                proc = convert(probe, src, dst, channels, data, stage, fault)
                marker = f"PCM24-FAULT {stage} {fault}".encode()
                assert proc.returncode and marker in proc.stderr and not proc.stdout, (stage, fault, proc)
                negative.append({"stage": stage, "channels": channels, "fault": fault,
                                 "exit": proc.returncode, "output_bytes": len(proc.stdout)})
    adjacent = []
    for fmt in ("s16le", "s32le"):
        width = 2 if fmt == "s16le" else 4
        data = bytes(range(18 * width))
        for stage in FORMATS:
            proc = convert(probe, fmt, fmt, 2, data, stage, "refuse")
            assert proc.returncode == 0 and proc.stdout == data and not calls(proc), (fmt, stage, proc.stderr)
        adjacent.append(fmt)
    return {"ffmpeg_positive": positive, "ffmpeg_refusals": negative,
            "same_pcm_object_unreached_for": adjacent}


def probe_frames(exe, channels, data):
    layout = "mono" if channels == 1 else "stereo"
    proc = run(exe, ["-v", "error", "-f", "s24be", "-sample_rate", "8000", "-ch_layout", layout,
                     "-show_frames", "-show_entries", "frame=pts,nb_samples,channels,sample_fmt",
                     "-of", "json", "pipe:0"], data)
    assert proc.returncode == 0, proc.stderr
    return json.loads(proc.stdout)["frames"], b"Invalid PCM packet" in proc.stderr


def packet_tails(root, instrumented):
    cases = []
    for stage, (src, dst, width, _) in FORMATS.items():
        for channels in (1, 2):
            group = channels * width
            for complete, tail in [(0, 0), (0, group - 1), (3, 0),
                                   *((3, length) for length in range(1, group))]:
                size = complete * group + tail
                data = bytes((i * 29 + 199) & 255 for i in range(size))
                expect = oracle(stage, data[:complete*group])
                row = {"stage": stage, "channels": channels, "input_bytes": size,
                       "complete_frames": complete, "tail_bytes": tail, "output_bytes": len(expect)}
                outputs = [convert(exe, src, dst, channels, data) for exe in
                           (root / "stock/ffmpeg", root / "vive/ffmpeg", instrumented)]
                for proc in outputs:
                    assert proc.stdout == expect and bool(proc.returncode) == bool(tail), (row, proc)
                    assert (b"Invalid PCM packet" in proc.stderr) == bool(tail), (row, proc.stderr)
                assert all(proc.returncode == outputs[0].returncode for proc in outputs), row
                seen = calls(outputs[-1])
                assert all(input_size == complete*group for _, input_size, _ in seen), (row, seen)
                assert bool(seen) == bool(complete), (row, seen)
                row["ffmpeg_xerror_exit"] = outputs[0].returncode
                if stage == "decode":
                    frames = [{"pts": 0, "nb_samples": complete, "channels": channels,
                               "sample_fmt": "s32"}] if complete else []
                    for mode in ("stock", "vive"):
                        actual, error = probe_frames(root / mode / "ffprobe", channels, data)
                        assert actual == frames and error == bool(tail), (row, actual, error)
                    row["ffprobe_frames"] = frames
                    row["ffprobe_invalid_packet_diagnostic"] = bool(tail)
                cases.append(row)
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=OUT)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    root = args.out.resolve()
    refs = {mode: registration(root / mode) for mode in ("stock", "vive")}
    assert refs == {"stock": [], "vive": sorted("vive_" + entry for entry in ENTRIES)}, refs
    report = {"ffmpeg_release": RELEASE, "ffmpeg_source_revision": REVISION,
              "host": platform.system() + " " + platform.machine(), "pcm_object_refs": refs}
    with tempfile.TemporaryDirectory() as tmp:
        temp = Path(tmp)
        probe, cc = relink(root, temp)
        report.update(codec_controls(root, probe))
        report["ffmpeg_packet_tails"] = packet_tails(root, probe)
        report["forced_endian_adapters"] = endian_controls(root / "vive", temp, cc)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"PCM_S24BE encode/decode routing, eight refusal/short results, "
          f"{len(report['ffmpeg_packet_tails'])} raw packet cases and both forced byte orders passed.")


if __name__ == "__main__":
    main()
