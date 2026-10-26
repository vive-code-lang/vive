#!/usr/bin/env python3
"""Qualify a stock MPEG-4 B-frame decode → encode using FFmpeg 8.1.1.

python3 ports/ffmpeg/recode/stock_check.py --stock-build DIR --report DIR
--work DIR keeps the generated source, raw YUV, Matroska files and debug logs.
"""
import argparse
import csv
import json
import platform
import re
import sys
import tempfile
from contextlib import nullcontext
from fractions import Fraction
from pathlib import Path
from zlib import crc32

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PORT))
from encode.check import ENC_IN, ENC_OUT, MUX_IN, arguments, compare_observation, make_clip, observe
from reference import RELEASE, REVISION
from remux.check import dump_bytes, frames, good, run, same, ticks

FPS = Fraction(24000, 1001)
WIDTH, HEIGHT = 96, 64
DECODE = re.compile(r"decoder -> pts:(\S+) pts_time:\S+ pkt_dts:(\S+) pkt_dts_time:\S+ "
                    r"duration:(\S+) duration_time:\S+ keyframe:(\d+) frame_type:(\d+) time_base:(\S+)")
PICTURE_TYPES = {1: "I", 2: "P", 3: "B"}
COLUMNS = {
    "streams": "case codec_name profile level codec_tag_string width height pix_fmt sample_aspect_ratio field_order color_range color_space color_primaries color_transfer chroma_location r_frame_rate avg_frame_rate time_base extradata_hex",
    "packets": "case index enc_pts enc_dts enc_duration frames_sent output_phase mux_pts mux_dts mux_duration pts dts duration raw_pts raw_dts raw_duration flags bytes crc32",
    "pictures": "case index enc_input_pts enc_input_time_base display_pts picture_type yuv_bytes yuv_crc32",
    "decoder": "case index pts pkt_dts duration key picture_type time_base phase",
}


def planes(ffmpeg, path):
    return good([ffmpeg, "-v", "error", "-threads:v", "1", "-i", path, "-map", "0:v:0",
                 "-fps_mode", "passthrough", "-pix_fmt", "yuv420p", "-c:v", "rawvideo",
                 "-threads:v", "1", "-f", "rawvideo", "pipe:1"]).stdout


def trace(stderr):
    # Decoder, encoder and muxer are separate stock worker threads. Only each
    # worker's own ordered events are used to locate a drain or count input.
    dec, enc_in, enc_out, mux = [], [], [], []
    decoder_eof = encoder_eof = False
    for line in stderr.decode().splitlines():
        if "Decoder thread received EOF packet" in line:
            decoder_eof = True
        elif "Encoder thread received EOF" in line:
            encoder_eof = True
        elif m := DECODE.search(line):
            pts, dts, dur, key, typ, tb = m.groups()
            dec.append([None if pts == "NOPTS" else int(pts), None if dts == "NOPTS" else int(dts),
                        int(dur), int(key), PICTURE_TYPES[int(typ)], tb, "drain" if decoder_eof else "input"])
        elif m := ENC_IN.search(line):
            enc_in.append([int(m[1]), m[2]])
        elif m := ENC_OUT.search(line):
            enc_out.append([*map(int, m.groups()), len(enc_in), "drain" if encoder_eof else "input"])
        elif m := MUX_IN.search(line):
            mux.append(list(map(int, m.groups())))
    return dict(dec=dec, decoder_eof=decoder_eof, enc_in=enc_in, enc_out=enc_out,
                encoder_eof=encoder_eof, mux=mux)


def media(ffmpeg, ffprobe, path):
    parsed = observe(ffprobe, path)
    raw = observe(ffprobe, path, nofill=True)
    display = frames(ffprobe, path)
    pixels = planes(ffmpeg, path)
    stream, = parsed["streams"]
    same("progressive 8-bit video profile",
         [stream[k] for k in ("codec_name", "width", "height", "pix_fmt", "field_order")],
         ["mpeg4", WIDTH, HEIGHT, "yuv420p", "progressive"])
    same("decoded frame extents", len(pixels), WIDTH*HEIGHT*3//2*len(display))
    return parsed, raw, display, pixels


def crc(data):
    return f"{crc32(data):08x}"


def record(tables, name, content, log=None):
    parsed, raw, display, pixels = content
    stream, = parsed["streams"]
    fields = COLUMNS["streams"].split()[1:-1]
    tables["streams"].append([name, *(stream.get(k) for k in fields), dump_bytes(stream["extradata"]).hex()])
    for i, (p, q) in enumerate(zip(parsed["packets"], raw["packets"], strict=True)):
        enc = log["enc_out"][i] if log else [None]*5
        mux = log["mux"][i][:3] if log else [None]*3
        tables["packets"].append([name, i, *enc, *mux, *(p.get(k) for k in ("pts", "dts", "duration")),
                                  *(q.get(k) for k in ("pts", "dts", "duration")), p["flags"],
                                  len(p["data"]), crc(p["data"])])
    size = WIDTH*HEIGHT*3//2
    for i, f in enumerate(display):
        enc = log["enc_in"][i] if log else [None, None]
        tables["pictures"].append([name, i, *enc, f["best_effort_timestamp"], f["pict_type"], size,
                                   crc(pixels[i*size:(i+1)*size])])
    if log:
        tables["decoder"].extend([name, i, *row] for i, row in enumerate(log["dec"]))


def command(ffmpeg, work, case, src, limit, stream, staged):
    name = f"{case}-{'raw' if staged else 'direct'}"
    out = work / f"{name}.mkv"
    if staged:
        # A headerless raw frame carries pixels only. Restore measured source
        # cadence, display aspect and color metadata when opening the replay.
        sar = Fraction(stream["sample_aspect_ratio"].replace(":", "/"))
        dar = sar * Fraction(WIDTH, HEIGHT)
        inp = ["-f", "rawvideo", "-pixel_format", "yuv420p", "-video_size", f"{WIDTH}x{HEIGHT}",
               "-framerate", stream["avg_frame_rate"], "-i", src]
        props = ["-aspect", f"{dar.numerator}:{dar.denominator}", "-color_range", stream["color_range"],
                 "-chroma_sample_location", stream["chroma_location"]]
    else:
        inp, props = ["-f", "matroska", "-i", src], []
    opts = ["-map", "0:v:0", "-an", *props, "-c:v", "mpeg4", "-bf", "2", "-g", "12", "-q:v", "3",
            "-threads:v", "1", *(["-frames:v", str(limit)] if limit is not None else []), "-f", "matroska"]
    result = good([ffmpeg, "-nostats", "-hide_banner", "-loglevel", "verbose", "-debug_ts", "-y",
                   "-threads:v", "1", *inp, *opts, out])
    (work / f"{name}.log").write_bytes(result.stderr)
    return out, trace(result.stderr)


def make_source(ffmpeg, ffprobe, work, n, tables):
    name = f"source-{n}"
    clip = make_clip(work, name, WIDTH, HEIGHT, FPS, n, "motion")
    src = work / f"{name}.mkv"
    good([ffmpeg, "-v", "error", "-y", *arguments(clip.path, src, threads=1)])
    content = media(ffmpeg, ffprobe, src)
    parsed, _, display, pixels = content
    stream, = parsed["streams"]
    same("source stream rate", stream["avg_frame_rate"], str(FPS))
    same("source display length", len(display), n)
    same("source CFR display time", [f["best_effort_timestamp"] for f in display],
         [ticks(i, 1/FPS, stream["time_base"]) for i in range(n)])
    if n == 29:
        same("long fixture uses all three picture types", {f["pict_type"] for f in display}, {"I", "P", "B"})
        assert pixels != b"".join(clip.frames)
        pts = [p["pts"] for p in parsed["packets"]]
        assert pts != sorted(pts)
    raw = work / f"{name}.yuv"
    raw.write_bytes(pixels)
    record(tables, name, content)
    return src, raw, content


def qualify(ffmpeg, ffprobe, work, name, source, limit, tables):
    src, raw_file, src_content = source
    src_obs, _, src_display, _ = src_content
    stream, = src_obs["streams"]
    n = len(src_display)
    count = min(n, limit) if limit is not None else n
    direct, d = command(ffmpeg, work, name, src, limit, stream, False)
    control, c = command(ffmpeg, work, name, raw_file, limit, stream, True)
    for k in ("enc_in", "enc_out", "encoder_eof", "mux"):
        same(f"{name} actual encoder and pre-mux {k}", d[k], c[k])
    same("accepted frames", len(d["enc_in"]), count)
    same("encoder EOF observed", d["encoder_eof"], True)
    same("encoder packets", len(d["enc_out"]), count)
    same("mux packets", len(d["mux"]), count)
    summary = dict(source_frames=n, limit=limit, encoder_inputs=count, decoder_outputs_observed=len(d["dec"]),
                   decoder_eof_observed=d["decoder_eof"], decoder_drain_pts=[r[0] for r in d["dec"] if r[-1]=="drain"],
                   encoder_drain_pts=[r[0] for r in d["enc_out"] if r[-1]=="drain"])
    if not count:
        for path in (direct, control):
            result = run([ffprobe, "-v", "error", "-show_streams", path])
            same("pinned ffprobe rejects the zero-frame Matroska output", result.returncode, 1)
        summary.update(direct_bytes=direct.stat().st_size, raw_control_bytes=control.stat().st_size,
                       ffmpeg_exit=0, ffprobe_exit=1)
        tables["decoder"].extend([name, i, *row] for i, row in enumerate(d["dec"]))
        return summary
    actual = media(ffmpeg, ffprobe, direct)
    expected = media(ffmpeg, ffprobe, control)
    for i, mode in enumerate(("normal", "+nofillin")):
        compare_observation(f"{name} {mode}", actual[i], expected[i])
    display = lambda fs: [(f["best_effort_timestamp"], f["pict_type"]) for f in fs]
    same("control display order/types", display(actual[2]), display(expected[2]))
    same("all decoded output Y/U/V bytes in display order", actual[3], expected[3])
    same("display time admission", [f["best_effort_timestamp"] for f in actual[2]],
         [f["best_effort_timestamp"] for f in src_display[:count]])
    same("decoder trace to displayed source pictures", [(r[0],r[4]) for r in d["dec"]],
         display(src_display[:len(d["dec"])]))
    decode_tb = stream["time_base"]
    for frame, (t, tb) in zip(src_display[:count], d["enc_in"], strict=True):
        same("input clock quantizes to encoder clock", t, ticks(frame["best_effort_timestamp"], decode_tb, tb))
    if count == n:
        same("natural EOF returned a previously delayed picture", summary["decoder_drain_pts"],
             [src_display[-1]["best_effort_timestamp"]])
    assert summary["encoder_drain_pts"], name
    output_tb = actual[0]["streams"][0]["time_base"]
    for enc, mux, p in zip(d["enc_out"], d["mux"], actual[0]["packets"], strict=True):
        same("actual encoder → mux submission clock and size", mux,
             [*(ticks(t, d["enc_in"][0][1], output_tb) for t in enc[:3]), len(p["data"])])
    if count == n:
        changed = sum(p["data"] != q["data"] for p,q in zip(actual[0]["packets"], src_obs["packets"], strict=True))
        summary["source_packets_changed_on_reencode"] = changed
        if n == 29:
            assert changed and actual[3] != src_content[3]
    record(tables, name, actual, d)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build", type=Path, required=True, help="pinned stock ffmpeg + ffprobe directory")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--report", type=Path, help="directory for the compact JSON and TSV observations")
    a = parser.parse_args()
    stock = a.stock_build.resolve()
    ffmpeg, ffprobe = (stock/n for n in ("ffmpeg", "ffprobe"))
    versions = {p.name: good([p, "-version"]).stdout.decode().splitlines()[0] for p in (ffmpeg, ffprobe)}
    assert all(f"version {RELEASE} " in v for v in versions.values()), versions
    with nullcontext(a.work) if a.work else tempfile.TemporaryDirectory(prefix="vive-stock-recode-") as w:
        work = Path(w).resolve()
        work.mkdir(parents=True, exist_ok=True)
        tables = {name: [] for name in COLUMNS}
        inputs = {n: make_source(ffmpeg, ffprobe, work, n, tables) for n in (1, 2, 3, 4, 29)}
        cases = {f"natural-{n}": (n,None) for n in inputs}
        cases.update((f"cap-{cap}", (29,cap)) for cap in (0, 1, 2, 3, 4, 12, 32))
        results = {name: qualify(ffmpeg, ffprobe, work, name, inputs[n], cap, tables)
                   for name, (n, cap) in cases.items()}
    if a.report:
        a.report.mkdir(parents=True, exist_ok=True)
        summary = dict(reference_pin=REVISION, versions=versions, platform=platform.platform(),
                       profile="96x64 progressive limited-range YUV420P, zero-origin CFR 24000/1001, SAR 4:3, one video stream",
                       source_and_output_encoding="Native MPEG-4 in Matroska with -bf 2 -g 12 -q:v 3 -threads:v 1",
                       control="Stock decodes the compressed input to tightly packed rawvideo. A separate rawvideo demux/encode receives its original rate, display aspect, range and chroma location.",
                       note="Each worker's EOF refers to its own debug trace. Capped decoder read-ahead is one observed scheduling outcome and can vary. Raw packet fields are ffprobe +nofillin. CRC32 identifies media in this record. The live test compares every compressed and decoded byte.",
                       cases=results)
        (a.report/"summary.json").write_text(json.dumps(summary, indent=2)+"\n")
        for name, rows in tables.items():
            with (a.report/f"{name}.tsv").open("w", newline="") as fp:
                writer = csv.writer(fp, delimiter="\t", lineterminator="\n")
                writer.writerow(COLUMNS[name].split())
                writer.writerows(rows)
    print(f"Stock accepted {len(results)} direct/raw pairs, {sum(c['encoder_inputs'] for c in results.values())} encoded pictures.")


if __name__ == "__main__":
    main()
