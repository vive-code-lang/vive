# SPDX-License-Identifier: LGPL-2.1-or-later
"""Compare muxer-generated Matroska seeks, cue coordinates and incremental indexing."""
import argparse
import ctypes
import platform
import re
import sys
import json
from pathlib import Path
import struct
import subprocess

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.seek.native_build import CORE, HERE, ROOTS, library

from matroska.seek.check import api, element, helpers, run, uint

CUES = 0x1c53bb6b
CLUSTER = 0x1f43b675
IMPORTS = sorted("vive_" + name for name in ROOTS)


def vint(data, at, keep=False):
    width = 9 - data[at].bit_length()
    val = int.from_bytes(data[at:at+width], "big")
    mask = 1 << (7 * width)
    return (val if keep else val - mask), width


def children(data, start, end):
    while start < end:
        tag, wi = vint(data, start, True)
        size, ws = vint(data, start + wi)
        body = start + wi + ws
        stop = end if size == (1 << (7 * ws)) - 1 else body + size
        assert stop <= end
        yield tag, start, body, stop
        start = stop


def decode_cues(data, explicit=False):
    (_, _, _, header), (_, segment_at, segment, end) = children(data, 0, len(data))
    roots = list(children(data, segment, end))
    cluster_blocks = {}
    for tag, at, body, stop in roots:
        if tag == CLUSTER:
            blocks = [begin - body for kind, begin, _, _ in children(data, body, stop) if kind in (0xa3, 0xa0)]
            cluster_blocks[at-segment] = blocks
    cue = next((node for node in roots if node[0] == CUES), None)
    if not cue:
        return [], None, len(cluster_blocks)
    _, cue_at, cue_start, cue_stop = cue
    points, edited = [], []
    for tag, _, body, stop in children(data, cue_start, cue_stop):
        if tag != 0xbb:
            continue
        parts, coords, stamp = [], [], None
        for field, start, a, b in children(data, body, stop):
            if field != 0xb7:
                if field == 0xb3:
                    stamp = int.from_bytes(data[a:b], "big")
                parts.append(data[start:b])
                continue
            values = {kind: int.from_bytes(data[x:y], "big") for kind, _, x, y in children(data, a, b)}
            track, cluster, relative = (values[k] for k in (0xf7, 0xf1, 0xf0))
            ordinal = cluster_blocks[cluster].index(relative) + 1
            assert 0x5378 not in values
            coords.append((track, cluster, relative, ordinal if explicit else 1))
            positions = data[a:b] + (uint(0x5378, ordinal) if explicit else b"")
            parts.append(element(0xb7, positions))
        newbody = b"".join(parts)
        if explicit and not points:
            # A legal global Void makes this first CuePoint exceed the AVIO
            # small-read window, exercising native temporary packet ownership.
            newbody += element(0xec, bytes(300))
        points.append((newbody, stamp, coords))
        edited.append(element(0xbb, newbody))
    if explicit:
        # The stock file uses a fixed-width Segment size and a trailing Cues.
        # Alter only Cues and that size. Existing cluster and SeekHead offsets stay valid.
        assert cue_stop == end and end == len(data) and segment_at == header
        _, iid = vint(data, segment_at, True)
        ws = segment - segment_at - iid
        new_segment = data[segment:cue_at] + element(CUES, b"".join(edited))
        data = data[:segment_at+iid] + helpers["vint"](len(new_segment), ws) + new_segment
    return points, data, len(cluster_blocks)


def make_fixtures(stock, work):
    common = [stock / "ffmpeg", "-v", "error", "-y", "-fflags", "+bitexact"]
    for track in range(2):
        raw = work / f"track-{track}.raw"
        raw.write_bytes(b"".join(struct.pack("<h", ((s * (11 + track * 18) % 65536) - 32768))
                                 for s in range(32000)))
        common += ["-f", "s16le", "-ar", "8000", "-ac", "1", "-i", raw]
    common += ["-map", "0:a", "-map", "1:a", "-c:a", "pcm_s16le", "-flags", "+bitexact",
               "-fflags", "+bitexact", "-write_crc32", "0", "-cluster_time_limit", "180", "-f", "matroska"]
    file = work / "mux-file.mkv"
    run([*common, file])
    pipe = work / "mux-pipe.mkv"
    pipe.write_bytes(run([*common, "pipe:1"]))
    points, _, clusters = decode_cues(file.read_bytes())
    extra, data, _ = decode_cues(file.read_bytes(), explicit=True)
    assert points and any(block > 1 for _, _, rows in extra for _, _, _, block in rows)
    explicit = work / "mux-explicit-block.mkv"
    explicit.write_bytes(data)
    pipoints, _, count = decode_cues(pipe.read_bytes())
    assert not pipoints and count > 1
    compressed = work / "mux-pcm-flac.mkv"
    run([*common, "-c:a:1", "flac", compressed])
    flacpoints, _, fc = decode_cues(compressed.read_bytes())
    compressed_pipe = work / "mux-pcm-flac-pipe.mkv"
    compressed_pipe.write_bytes(run([*common, "-c:a:1", "flac", "pipe:1"]))
    pfpoints, _, pfc = decode_cues(compressed_pipe.read_bytes())
    assert not pfpoints
    return [(file, points, clusters), (explicit, extra, clusters), (pipe, pipoints, count),
            (compressed, flacpoints, fc), (compressed_pipe, pfpoints, pfc)]


def source_control(tree, tmp, native, runtime, cc, category):
    import shlex
    if category == "cue":
        # Preserve relative imports in the independent mutation source tree.
        module = tmp / "src" / "seek" / "cues.vive"
        module.parent.mkdir(parents=True, exist_ok=True)
        for name in ("ebml.vive",):
            dest = module.parent.parent / name
            if not dest.exists():
                dest.symlink_to(HERE.parent / name)
        old, new = "return time, positions, last", "time +%= 128\n  return time, positions, last"
        s = (HERE / "cues.vive").read_text()
        kwargs = {"cue_source": module}
    else:
        module = tmp / "grow.vive"
        old, new = "pump_cluster host else finished", "goto finished"
        s = (HERE / "grow.vive").read_text()
        kwargs = {"grow_source": module}
    assert s.count(old) == 1
    module.write_text(s.replace(old, new))
    obj = library(tmp / "link", native, cc, runtime, **kwargs)
    commands = run(["make", "-snW", "libavformat/libavformat.a", "V=1", "ffprobe_g"], tree).decode().splitlines()
    cmd, = [shlex.split(line) for line in commands if " -o ffprobe_g " in line]
    exe = tmp / "ffprobe"
    cmd[cmd.index("ffprobe_g")] = str(exe)
    cmd[cmd.index("-lvive_mkvseek")] = str(obj)
    subprocess.run(cmd, cwd=tree, check=True)
    return exe


def capture(args, data=None):
    result = subprocess.run(args, input=data, capture_output=True, timeout=30)
    assert b"Sanitizer" not in result.stderr and b"runtime error:" not in result.stderr, result.stderr
    return result


def interval(exe, src, stream, selection, stdin=False):
    inp = "pipe:0" if stdin else src
    # Backward seeks on a pipe depend on the bytes retained by AVIO. Fix
    # its read partition so the two processes see the same nonseekable input.
    transport = ["-blocksize", "1"] if stdin else []
    cmd = [exe, "-v", "error", *transport, "-select_streams", f"a:{stream}", "-read_intervals", selection,
           "-show_packets", "-show_data", "-of", "json", inp]
    return capture(cmd, src.read_bytes() if stdin else None)


def unusual_cues(stock, checked, source, work):
    raw = source.read_bytes()
    _, (_, segment_at, segment, end) = children(raw, 0, len(raw))
    _, cue_at, cue_body, cue_end = next(x for x in children(raw, segment, end) if x[0] == CUES)
    _, _, start, stop = next(children(raw, cue_body, cue_end))
    tail = raw[stop:cue_end]
    cases = (
        ("split-window", element(0xec, bytes(70000)), None),
        ("unknown-child", element(0x9a, b"a"), None),
        ("invalid-time", element(0xb3, bytes(9)), b"Invalid length"),
        ("unknown-size", b"\xb7\xff", b"Unknown-sized element"),
        ("bad-id", b"\x00", b"invalid as first byte"),
        ("short-child", b"\xb3\x82\x01", b"exceeds containing master"),
    )
    results = {}
    for label, suffix, diagnostic in cases:
        body = raw[segment:cue_at] + element(CUES, element(0xbb, raw[start:stop] + suffix) + tail)
        altered = work / (label + ".mkv")
        # Preserve the original fixed-width Segment header and layer-one positions.
        _, id_width = vint(raw, segment_at, True)
        altered.write_bytes(raw[:segment_at + id_width] +
                            helpers["vint"](len(body), segment-segment_at-id_width) + body)
        pair = [interval(tree / "ffprobe", altered, 0, "0.500%+#4") for tree in (stock, checked)]
        def evidence(result):
            log = re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ address", result.stderr)
            return result.returncode, result.stdout, log
        reference = evidence(pair[0])
        assert evidence(pair[1]) == reference, (label, pair[0].stderr, pair[1].stderr)
        if diagnostic:
            assert diagnostic in reference[2], (label, reference[2])
        results[label] = {"status": reference[0], "packets": len(json.loads(reference[1]).get("packets", [])),
                          "diagnostic": diagnostic.decode() if diagnostic else None}
    return results


def main(stock, checked, work, native, runtime, cc):
    work.mkdir(parents=True, exist_ok=True)
    fixtures = make_fixtures(stock, work)
    tables = []
    for tree, expected in ((stock, []), (checked, IMPORTS)):
        symbols = run(["nm", "-u", tree / "libavformat/matroskadec.o"]).decode()
        assert sorted({line.split()[-1].lstrip("_") for line in symbols.splitlines()} & set(IMPORTS)) == expected
        tables.append(api(tree, work))
    compiled = work / "cue-positions.so"
    objects = [checked.parent / "link" / (name + ".o") for name in ("mkv_cue_measure", "mkv_cue_next")]
    subprocess.run([cc, "-shared", *objects, "-o", compiled], check=True)
    checked_cues = ctypes.CDLL(str(compiled))
    word = ctypes.c_uint64
    pointer = ctypes.POINTER(word)
    checked_cues.vive_mkv_cue_measure.argtypes = [ctypes.c_void_p, ctypes.c_size_t, *[pointer] * 3]
    checked_cues.vive_mkv_cue_next.argtypes = [ctypes.c_void_p, ctypes.c_size_t, word, *[pointer] * 5]
    checked_cues.vive_mkv_cue_measure.restype = checked_cues.vive_mkv_cue_next.restype = ctypes.c_bool
    controls = {}
    for category in ("cue", "growth"):
        out = work / category
        out.mkdir(exist_ok=True)
        controls[category] = source_control(checked, out, native, runtime, cc, category)
    cases, mutations = [], {}
    for src, points, clusters in fixtures:
        ncoords, nondefault = 0, 0
        for blob, stamp, coords in points:
            time, count, last = (word() for _ in range(3))
            assert checked_cues.vive_mkv_cue_measure(blob, len(blob), ctypes.byref(time), ctypes.byref(count),
                                                     ctypes.byref(last))
            assert (time.value, count.value) == (stamp, len(coords))
            cursor = word()
            for coord in coords:
                result = [word() for _ in range(4)]
                assert checked_cues.vive_mkv_cue_next(blob, len(blob), cursor, ctypes.byref(cursor),
                                                      *(ctypes.byref(value) for value in result))
                assert tuple(value.value for value in result) == coord
            ncoords += len(coords)
            nondefault += sum(block > 1 for _, _, _, block in coords)
        case = observe(stock, checked, tables, src, clusters, len(points), ncoords, nondefault)
        case["max_cue_body_bytes"] = max((len(blob) for blob, _, _ in points), default=0)
        cases.append(case)
        for category, target, tick in (("cue", "mux-file", 250), ("growth", "mux-pipe", 2500)):
            if src.stem == target:
                selection = f"{tick/1000:.3f}%+#3"
                pts = []
                for exe in (checked / "ffprobe", controls[category]):
                    probe = interval(exe, src, 0, selection)
                    assert probe.returncode == 0
                    pts.append([p["pts"] for p in json.loads(probe.stdout).get("packets", [])])
                assert pts[0] != pts[1], (src, category)
                mutations[category] = {"file": target, "target_ms": tick,
                                       "original_pts": pts[0], "source_mutant_pts": pts[1]}
    fallback = unusual_cues(stock, checked, fixtures[0][0], work)
    return {"upstream": "239f2c733de417201d7ad3b3b8b0d9b63285b2b1",
            "host": platform.system() + " " + platform.machine(),
            "cc_version": run([cc, "--version"]).decode().splitlines()[0],
            "registered_imports": IMPORTS,
            "cases": cases, "source_controls": mutations, "unusual_cues": fallback}


def observe(stock, checked, tables, src, clusters, points, positions, nondefault):
    targets = (0, 75, 500, 1600, 2500, 3500, 3990, 4550)
    result = {"file": src.stem, "clusters": clusters, "cue_points": points, "cue_positions": positions,
              "nondefault_block_numbers": nondefault, "api_seeks": 0, "api_with_packets": 0,
              "ffprobe_intervals": 0, "stdin_intervals": [], "clips": []}
    for stream in (0, 1):
        for tick in targets:
            for flags, method in ((1, "frame"), (0, "frame"), (1, "file"), (5, "frame")):
                pair = [capture([exe, src, str(stream), str(tick), str(flags), method]) for exe in tables]
                assert (pair[0].returncode, pair[0].stdout) == (pair[1].returncode, pair[1].stdout), (src, stream, tick, method, flags)
                result["api_seeks"] += 1
                result["api_with_packets"] += len(pair[0].stdout.splitlines()) > 1
            sel = f"{tick/1000:.3f}%+#4"
            pair = [interval(tree / "ffprobe", src, stream, sel) for tree in (stock, checked)]
            assert pair[0].returncode == pair[1].returncode == 0 and pair[0].stdout == pair[1].stdout, (src, stream, sel)
            result["ffprobe_intervals"] += 1
        selection = "2.500%+#3,0.500%+#2,3.990%+#2"
        for stdin in (False, True):
            pair = [interval(tree / "ffprobe", src, stream, selection, stdin) for tree in (stock, checked)]
            assert (pair[0].returncode, pair[0].stdout) == (pair[1].returncode, pair[1].stdout), (src, stream, stdin)
            pts = [p["pts"] for p in json.loads(pair[0].stdout).get("packets", [])]
            if stdin:
                result["stdin_intervals"].append({"stream": stream, "status": pair[0].returncode, "pts": pts})
            else:
                assert any(x > y for x, y in zip(pts, pts[1:]))
                result["ffprobe_intervals"] += 1
        args = ["-v", "error", "-ss", "2.500", "-i", src, "-map", f"0:a:{stream}",
                "-t", "0.200", "-f", "s16le", "-c:a", "pcm_s16le", "pipe:1"]
        clip = [run([tree / "ffmpeg", *args]) for tree in (stock, checked)]
        assert clip[0] == clip[1] and clip[0]
        result["clips"].append({"stream": stream, "decoded_bytes": len(clip[0])})
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "work", "report"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=CORE / "runtime")
    p.add_argument("--cc", default="cc")
    args = p.parse_args()
    results = main(args.stock.resolve(), args.checked.resolve(), args.work.resolve(), args.native_c.resolve(),
                   args.runtime.resolve(), args.cc)
    args.report.write_text(json.dumps(results, indent=2) + "\n")
    for case in results["cases"]:
        print(case["file"], case["api_seeks"], case["ffprobe_intervals"])
