# SPDX-License-Identifier: LGPL-2.1-or-later
"""Round-trip authentic Matroska video, BlockAdditions and registered track mappings."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

PORT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PORT))
from h26x.lcevc_decode_frames.check import command
from matroska.check import element, uint
from matroska.seek.mux_check import children

SEGMENT, INFO, TRACKS, CLUSTER = 0x18538067, 0x1549A966, 0x1654AE6B, 0x1F43B675
ENTRY, MAXIMUM, MAPPING, MAP_TYPE, MAP_ID = 0xAE, 0x55EE, 0x41E4, 0x41E7, 0x41F0
GROUP, ADDITIONS, MORE, ADD_ID, ADD_DATA = 0xA0, 0x75A1, 0xA6, 0xEE, 0xA5
V_NOVA = bytes.fromhex("b4005000")


def fields(payload):
    return [(tag, payload[a:b]) for tag, _, a, b in children(payload, 0, len(payload))]


def number(raw):
    return int.from_bytes(raw, "big")


def inspect(path):
    segment = dict(fields(path.read_bytes()))[SEGMENT]
    roots = fields(segment)
    tracks = []
    records = []
    for tag, body in roots:
        if tag == TRACKS:
            for kind, entry in fields(body):
                if kind != ENTRY:
                    continue
                values = fields(entry)
                maximum = number(dict(values).get(MAXIMUM, b""))
                maps = [dict(fields(data)) for key, data in values if key == MAPPING]
                tracks.append((maximum, {number(m[MAP_ID]): number(m[MAP_TYPE]) for m in maps if MAP_ID in m}))
        if tag == CLUSTER:
            for kind, group in fields(body):
                if kind != GROUP:
                    continue
                for key, additions in fields(group):
                    if key != ADDITIONS:
                        continue
                    record = {}
                    for tag_more, more in fields(additions):
                        if tag_more != MORE:
                            continue
                        parts = dict(fields(more))
                        add_id = number(parts.get(ADD_ID, b"\x01"))
                        if add_id in record:
                            raise ValueError(f"duplicate BlockAddID {add_id} in {path}")
                        record[add_id] = parts[ADD_DATA]
                    records.append(record)
    return tracks, records


def combine(source, hdr, out):
    """Add an authentic HDR10+ payload to the first original AV1 packet under source ID 7."""
    mixed = False
    header, (_, segment) = fields(source.read_bytes())
    roots = []
    for tag, body in fields(segment):
        if tag == TRACKS:
            entries = []
            for kind, data in fields(body):
                if kind == ENTRY:
                    kept = [element(k, v) for k, v in fields(data) if k not in (MAXIMUM, 0xBF)]
                    kept += [uint(MAXIMUM, 7), element(MAPPING, uint(MAP_ID, 7) + uint(MAP_TYPE, 4))]
                    entries.append(element(kind, b"".join(kept)))
            roots.append(element(tag, b"".join(entries)))
        if tag == INFO:
            roots.append(element(tag, body))
        if tag == CLUSTER:
            packets = []
            for kind, data in fields(body):
                if kind == GROUP and not mixed:
                    contents = []
                    for key, value in fields(data):
                        if key == ADDITIONS:
                            value += element(MORE, uint(ADD_ID, 7) + element(ADD_DATA, hdr))
                            mixed = True
                        if key != 0xBF:
                            contents.append(element(key, value))
                    data = b"".join(contents)
                if kind != 0xBF:
                    packets.append(element(kind, data))
            roots.append(element(tag, b"".join(packets)))
    assert mixed
    out.write_bytes(element(*header) + element(SEGMENT, b"".join(roots)))


def packets(probe, source, index=0):
    args = [probe, "-v", "error", "-select_streams", f"v:{index}", "-show_packets",
            "-show_entries", "packet=pts,dts,duration,flags,data_hash:packet_side_data=side_data_type",
            "-show_data_hash", "sha256", "-of", "json", source]
    return json.loads(subprocess.check_output(args))["packets"]


def remux(program, source, output, *, pipe=False):
    args = [program, "-hide_banner", "-loglevel", "error", "-y", "-i", source,
            "-map", "0:v:0", "-c:v", "copy", "-fflags", "+bitexact", "-f", "matroska"]
    if pipe:
        with output.open("wb") as f:
            subprocess.run([*args, "pipe:1"], stdout=f, check=True)
    else:
        subprocess.run([*args, output], check=True)


def qualify(args, work):
    samples = args.samples
    source = samples / "lcevc/L_AV1_854x480p_8bit8bit_2D_dd.mkv"
    hdr = samples / "mkv/hdr10_plus_vp9_sample.webm"
    alpha = samples / "vp8_alpha/vp8_video_with_alpha.webm"
    reference = packets(args.probe, source)
    _, expected = inspect(source)
    assert len(reference) == len(expected) == 30
    assert all(set(rec) == {4} and rec[4].startswith(V_NOVA) for rec in expected)
    assert all(p["side_data_list"] == [{"side_data_type": "LCEVC NAL data"}] for p in reference)

    stripped = [{k: v for k, v in p.items() if k != "side_data_list"} for p in reference]
    old = work / "old-mux.mkv"
    for program, out in ((args.stock, work / "stock.mkv"), (args.old_mux, old)):
        remux(program, source, out)
        assert not inspect(out)[1] and packets(args.probe, out) == stripped
    for pipe in (False, True):
        plain = work / f"plain-{pipe}.mkv"
        remux(args.ffmpeg, old, plain, pipe=pipe)
        assert not inspect(plain)[1] and packets(args.probe, plain) == stripped

    outputs = []
    for name, via_pipe in (("file", False), ("pipe", True)):
        first, second = (work / f"{name}-{n}.mkv" for n in (1, 2))
        remux(args.ffmpeg, source, first, pipe=via_pipe)
        remux(args.ffmpeg, first, second)
        for out, live in ((first, via_pipe), (second, False)):
            tracks, records = inspect(out)
            assert records == expected
            assert tracks == ([(5, {4: 4, 5: 4})] if live else [(4, {4: 4})])
            assert packets(args.probe, out) == reference
            outputs.append(out)
    print(f"30 AV1 packets, {sum(len(rec[4])-4 for rec in expected)} enhancement bytes, "
          "four file/pipe outputs: payloads, timestamps, typed side data and track mappings match")
    print("Unmodified FFmpeg and the pinned muxer with typed demuxing discarded all 30 enhancements")
    print("Plain AV1 retains the same packets without additions through file and pipe")

    for sample in (hdr, alpha):
        control, candidate = work / (sample.stem + "-native.mkv"), work / (sample.stem + "-checked.mkv")
        remux(args.old_mux, sample, control)
        remux(args.ffmpeg, sample, candidate)
        original_records = inspect(sample)[1]
        assert original_records and candidate.read_bytes() == control.read_bytes()
        assert inspect(control) == inspect(candidate)
        assert inspect(candidate)[1] == original_records
        assert packets(args.probe, control) == packets(args.probe, candidate)
        print(f"{sample.name}: {len(original_records)} original additions match the native muxer")

    mixed = work / "mixed.mkv"
    hdr_body = inspect(hdr)[1][0][4]
    combine(source, hdr_body, mixed)
    mixed_ref = packets(args.probe, mixed)
    for via_pipe in (False, True):
        out = work / f"mixed-{via_pipe}.mkv"
        remux(args.ffmpeg, mixed, out, pipe=via_pipe)
        tracks, records = inspect(out)
        assert tracks == [(5, {4: 4, 5: 4})]
        assert records[0] == {4: expected[0][4], 5: hdr_body} and records[1:] == expected[1:]
        assert packets(args.probe, out) == mixed_ref
    print("Co-occurring AV1 enhancement and HDR10+ retain distinct mapped IDs through file and pipe")

    # Two entries grow around a single-mapping track. Check both the
    # rewritten headers and the per-track packet bodies.
    multi = work / "multi.mkv"
    subprocess.run([args.ffmpeg, "-v", "error", "-i", mixed, "-i", source, "-map", "0:v",
                    "-map", "1:v", "-map", "0:v", "-c", "copy", multi], check=True)
    dual = (5, {4: 4, 5: 4})
    assert inspect(multi)[0] == [dual, (4, {4: 4}), dual]
    for i, ref in enumerate((mixed_ref, reference, mixed_ref)):
        assert packets(args.probe, multi, i) == ref

    if args.sdk:
        def planes(media, base=False):
            return subprocess.check_output(command(args.sdk, media, base, "libaom-av1", "rawvideo"))
        full, base = planes(source), planes(source, True)
        assert len(full) == 30 * 854 * 480 * 3 // 2 and len(base) == 30 * 428 * 240 * 3 // 2
        assert planes(old) == base
        for out in outputs:
            assert planes(out) == full and planes(out, True) == base
        print(f"30 enhanced 854x480 frames ({len(full)} bytes) and base 428x240 frames "
              f"({len(base)} bytes) match the original after both file/pipe generations")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("ffmpeg", "probe", "stock", "old-mux", "samples"):
        p.add_argument("--" + name, required=True, type=Path)
    p.add_argument("--sdk", type=Path, help="libaom/LCEVC decoder with deterministic SDK dithering")
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        qualify(a, Path(scratch))
