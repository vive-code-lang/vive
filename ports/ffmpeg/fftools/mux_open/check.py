"""Exercise the real output-opening path with identical native and checked commands."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def fixtures(folder):
    # Sixteen differently valued, 16x16 YUV420 frames at four frames per second.
    content = bytearray(b"YUV4MPEG2 W16 H16 F4:1 Ip A1:1 C420jpeg\n")
    for frame in range(16):
        content.extend(b"FRAME\n")
        content.extend(bytes((pixel * 5 + frame * 17) % 256 for pixel in range(384)))
    (folder / "input.y4m").write_bytes(content)
    (folder / "s16.pcm").write_bytes(bytes(range(256)) * 100)
    (folder / "input.srt").write_text("1\n00:00:00,100 --> 00:00:00,800\nfirst subtitle\n")
    (folder / "attach.bin").write_bytes(b"a binary payload\0with two sections\n")
    (folder / "empty.bin").write_bytes(b"")
    (folder / "taken.raw").write_bytes(b"retained")
    (folder / "presets").mkdir()
    (folder / "presets/mpeg4-known.avpreset").write_text("# encoder preset\n\nthreads=1\n")
    (folder / "presets/any.avpreset").write_text("threads=1\n")
    (folder / "presets/bad.avpreset").write_text("bad line without an equals sign\n")


def entries(broad):
    src = ["-i", "input.y4m"]
    raw = ["-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo"]
    mpeg = ["-threads", "1", "-c:v", "mpeg4", "-flags", "+bitexact"]
    mkv = ["-fflags", "+bitexact", "out.mkv"]
    frame = [*raw, "out.raw"]
    stats = ["-stats_enc_pre", "stats.txt", "-stats_enc_pre_fmt"]
    cases = [
        ("stdout-url", [*src, "-frames:v", "3", *raw, "-"], [], None, 1152),
        ("selected-stop", [*src, "-ss", "0.5", "-to", "1.25", *frame], ["out.raw"], None, 1152),
        ("duration-priority", [*src, "-ss", "0.5", "-to", "2", "-t", "0.5", *frame], ["out.raw"], None, 768),
        ("empty-stop", [*src, "-ss", "2", "-to", "2", *frame], [], "smaller than -ss", None),
        ("refuse-overwrite", ["-n", *src, *raw, "taken.raw"], [], "already exists", None),
        ("missing-destination", [*src, *raw, "missing/out.raw"], [], "Error opening output", None),
        ("unknown-format", [*src, "-f", "not-a-muxer", "out"], [], "is not known", None),
        ("stream-id", [*src, *mpeg, "-streamid", "0:0x23", *mkv], ["out.mkv"], None, None),
        ("invalid-stream-id", [*src, *mpeg, "-streamid", "0:0x2z", *mkv], [], "Invalid stream id", None),
        ("filter-streamcopy", [*src, "-c:v", "copy", "-vf", "null", *mkv], [], "Filtering and streamcopy", None),
        ("graph-streamcopy", [*src, "-filter_complex", "[0:v]null[v]", "-map", "[v]", "-c", "copy", *mkv], [], "Filtering and streamcopy", None),
        ("demux-timebase", [*src, "-enc_time_base:v", "demux", "-time_base:v", "1/4000", *mpeg, *mkv], ["out.mkv"], None, None),
        ("filter-timebase", [*src, "-enc_time_base:v", "filter", *mpeg, *mkv], ["out.mkv"], None, None),
        ("bad-timebase", [*src, "-time_base:v", "0/1", *frame], [], "Invalid time base", None),
        ("bad-encoder-timebase", [*src, "-enc_time_base:v", "1/0", *frame], [], "Invalid time base", None),
        ("fps-conflict", [*src, "-fpsmax", "2", "-r", "4", *frame], [], "Only one", None),
        ("sync-conflict", [*src, "-r", "4", "-fps_mode", "vfr", *frame], [], "contradictory", None),
        ("invalid-pixel-format", [*src, "-pix_fmt", "nonexistent", *frame], [], "Unknown pixel format", None),
        ("invalid-aspect", [*src, "-aspect", "0/1", *frame], [], "Invalid aspect ratio", None),
        ("bad-matrix", [*src, "-intra_matrix", "1,2,3", *mpeg, *mkv], [], "at coeff 2", None),
        ("quant-matrix", [*src, "-intra_matrix", ",".join(["16"] * 64), *mpeg, *mkv], ["out.mkv"], None, None),
        ("bad-overrides", [*src, "-rc_override", "0,2", *mpeg, *mkv], [], "error parsing rc_override", None),
        ("rate-controls", [*src, "-rc_override", "0,3,4/4,7,-70", *mpeg, *mkv], ["out.mkv"], None, None),
        ("encoder-preset", [*src, "-pre:v", "known", *mpeg, *mkv], ["out.mkv"], None, None),
        ("generic-preset", [*src, "-pre:v", "any", *mpeg, *mkv], ["out.mkv"], None, None),
        ("bad-preset", [*src, "-pre:v", "bad", *mpeg, *mkv], [], "Invalid line found", None),
        ("unknown-preset", [*src, "-pre:v", "absent", *mpeg, *mkv], [], "could not be opened", None),
        ("escaped-stats", [*src, *stats, r"\{frame\}={n};{pts}/{tb}", *mpeg, *mkv], ["out.mkv", "stats.txt"], None, None),
        ("invalid-stats-phase", [*src, *stats, "{dts}", *mpeg, *mkv], [], "may only be used post-encoding", None),
        ("invalid-stats-directive", [*src, *stats, "{blah}", *mpeg, *mkv], [], "Invalid format directive", None),
        ("empty-stats-directive", [*src, *stats, "{}", *mpeg, *mkv], [], "Empty formatting directive", None),
        ("unfinished-stats-directive", [*src, *stats, "abc{pts", *mpeg, *mkv], [], "Missing closing brace", None),
        ("bad-bsf", [*src, "-bsf:v", "missing_bsf", *frame], [], "Error parsing bitstream filter sequence", None),
        ("bad-keyframe", [*src, "-force_key_frames", "0,invalid", *mpeg, *mkv], [], "Invalid keyframe time", None),
        ("bad-chapter-offset", [*src, "-force_key_frames", "chapters+invalid", *mpeg, *mkv], [], "Invalid chapter time offset", None),
    ]
    if broad:
        audio = ["-f", "s16le", "-ar", "8000", "-ac", "1", "-i", "s16.pcm"]
        acodec = ["-threads", "1", "-c:a", "pcm_s16le", "-ar", "8000", "-f", "s16le", "out.pcm"]
        cases.extend([
            ("explicit-audio-settings", [*audio, "-ac", "2", "-channel_layout", "stereo", "-sample_fmt", "s16", *acodec], ["out.pcm"], None, 51200),
            ("bad-layout", [*audio, "-channel_layout", "junk-layout", *acodec], [], "Unknown channel layout", None),
            ("bad-sample-format", [*audio, "-sample_fmt", "junkfmt", *acodec], [], "Invalid sample format", None),
            ("subtitle-encoding", ["-i", "input.srt", "-c:s", "ass", *mkv], ["out.mkv"], None, None),
            ("subtitle-type-mismatch", ["-i", "input.srt", "-c:s", "dvbsub", *mkv], [], "only possible from text to text", None),
            ("attachment", [*src, *mpeg, "-attach", "attach.bin", "-metadata:s:t", "mimetype=application/octet-stream", *mkv], ["out.mkv"], None, None),
            ("empty-attachment", [*src, *mpeg, "-attach", "empty.bin", *mkv], [], "Could not get size", None),
            ("missing-attachment", [*src, *mpeg, "-attach", "not-found.bin", *mkv], [], "Could not open attachment file", None),
            ("copy-aspect", [*src, "-c:v", "copy", "-aspect", "2:1", "-time_base", "1:4", "-f", "nut", "out.nut"], ["out.nut"], None, None),
            ("pixel-alias", [*src, "-pix_fmt", "rgb48", "-frames:v", "1", *frame], ["out.raw"], None, 1536),
        ])
    return cases


def observe(exe, folder, args, outputs):
    for output in outputs:
        (folder / output).unlink(missing_ok=True)
    opts = ["-nostdin", "-loglevel", "error", "-bitexact"]
    if "-n" not in args:
        opts.append("-y")
    env = dict(os.environ, AVCONV_DATADIR=str(folder / "presets"), HOME=str(folder))
    run = subprocess.run([exe, *opts, *args], cwd=folder, env=env, capture_output=True)
    diagnostics = re.sub(rb"0x[0-9a-fA-F]+", b"ADDR", run.stderr)
    blobs = [(folder / name).read_bytes() for name in outputs if (folder / name).exists()]
    if "taken.raw" in args:
        assert (folder / "taken.raw").read_bytes() == b"retained"
    return run.returncode, diagnostics, run.stdout, blobs


def check(stock, candidate, broad=False):
    records = []
    with tempfile.TemporaryDirectory(prefix="mux-open-") as temporary:
        folders = [Path(temporary) / s for s in ("stock", "checked")]
        for folder in folders:
            folder.mkdir()
            fixtures(folder)
        for name, args, outputs, diagnostic, length in entries(broad):
            native, checked = [observe(exe, folder, args, outputs)
                               for folder, exe in zip(folders, (stock, candidate))]
            rc, err, stdout, blobs = checked
            if native != checked:
                raise AssertionError((name, native[:2], checked[:2],
                                      [len(x) for x in native[3]], [len(x) for x in blobs]))
            if diagnostic is not None:
                assert (rc == 0 if name == "refuse-overwrite" else rc != 0) and diagnostic.encode() in err, (name, rc, err)
            else:
                assert rc == 0 and len(blobs) == len(outputs) and all(blobs), (name, rc, err)
                if length is not None:
                    assert len(blobs[0] if outputs else stdout) == length, (name, length)
            if name == "attachment":
                assert (folders[1] / "attach.bin").read_bytes() in blobs[0]
            if name == "escaped-stats":
                lines = blobs[1].splitlines()
                assert len(lines) == 16 and lines[0].startswith(b"{frame}=0;0/"), lines[:2]
            records.append({"case": name, "exit_code": rc, "file_bytes": [len(x) for x in blobs],
                            "stdout_bytes": len(stdout)})
    return records


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--audio", action="store_true", help="also exercise full audio/subtitle muxing")
    args = p.parse_args()
    print(json.dumps(check(args.stock.resolve(), args.candidate.resolve(), args.audio), indent=2))
