# SPDX-License-Identifier: LGPL-2.1-or-later
"""Repack independently encoded PCM and FLAC into the four Matroska lace modes."""
from collections import Counter
import json
import struct
import subprocess

from matroska.check import block, cluster, dump_bytes, element, lace_wire, uint


def run(args, data=None, cwd=None):
    out = subprocess.run(args, input=data, capture_output=True, cwd=cwd)
    if out.returncode or b"Sanitizer" in out.stderr or b"runtime error:" in out.stderr:
        raise RuntimeError((args, out.returncode, out.stderr.decode(errors="replace")[:2000]))
    return out.stdout


def nodes(src, start, end):
    while start < end:
        wi = 9-src[start].bit_length()
        tag = int.from_bytes(src[start:start+wi], "big")
        ws = 9-src[start+wi].bit_length()
        a = start+wi+ws
        n = int.from_bytes(src[start+wi:a], "big") - (1 << (7*ws))
        b = end if n+1 == 1 << (7*ws) else a+n
        assert b <= end
        yield tag, start, a, b
        start = b


def packet_json(exe, path):
    return json.loads(run([exe, "-v", "error", "-fflags", "+nofillin+noparse",
                           "-show_streams", "-show_packets", "-show_data", "-of", "json", path]))


def mux(stock, work):
    cmd = [stock / "ffmpeg", "-v", "error", "-y"]
    for k in range(2):
        raw = work / f"track{k}.s16"
        raw.write_bytes(b"".join(struct.pack("<h", ((s*(11+k*18)) % 65536) - 32768) for s in range(32000)))
        cmd += ["-f", "s16le", "-ar", "8000", "-ac", "1", "-i", raw]
    cmd += ["-map", "0:a", "-map", "1:a", "-c:a:0", "pcm_s16le", "-c:a:1", "flac",
            "-flags", "+bitexact", "-fflags", "+bitexact", "-write_crc32", "0", "-cluster_time_limit", "180",
            "-f", "matroska"]
    file = work / "mux-file.mkv"
    pipe = work / "mux-pipe.mkv"
    run([*cmd, file])
    pipe.write_bytes(run([*cmd, "pipe:1"]))
    return file, pipe


def repack(source, media, work, mode, max_frames=False):
    """Reuse exact native encoded packets and private track parameters."""
    src = source.read_bytes()
    (_, _, _, head), (_, _, seg, end) = nodes(src, 0, len(src))
    info = tracks = None
    expected = {k: [p for p in media["packets"] if p["stream_index"] == k] for k in (0, 1)}
    steps = [expected[k][1]["pts"] - expected[k][0]["pts"] for k in (0, 1)]
    for tag, start, a, b in nodes(src, seg, end):
        if tag == 0x1549a966:
            info = src[start:b]
        if tag == 0x1654ae6b:
            entries = []
            for _, _, x, y in nodes(src, a, b):
                fields = [(field, begin, stop) for field, begin, _, stop in nodes(src, x, y)]
                raw = b"".join(src[begin:stop] for f, begin, stop in fields if f not in (0x9c, 0x23e383))
                entries.append(element(0xae, raw + uint(0x9c, 1) + uint(0x23e383, steps[len(entries)]*1000000)))
            tracks = element(tag, b"".join(entries))
    assert info and tracks
    groups = []
    counts = Counter()
    for track, packets in expected.items():
        i = 0
        while i < len(packets):
            take = min(4, len(packets)-i)
            frames = [dump_bytes(p["data"]) for p in packets[i:i+take]]
            if mode == 2:
                while len(frames) > 1 and any(len(f) != len(frames[0]) for f in frames):
                    frames.pop()
            take = len(frames)
            first = packets[i]["pts"]
            duration = sum(p.get("duration", steps[track]) for p in packets[i:i+take])
            if max_frames and track == 0 and not i:
                take = 1
                size = len(frames[0])//256
                assert size > 0 and size*256 == len(frames[0])
                frames = [frames[0][j*size:(j+1)*size] for j in range(256)]
                duration = steps[track]
            selected = mode if len(frames) > 1 else 0
            in_group = len(groups) % 2 == 0 or len(frames) == 256
            flags = (0 if in_group else 0x80) | selected << 1
            payload = frames[0] if not selected else lace_wire(frames, selected)
            wire = block(track+1, 0, flags, payload)
            wrapped = element(0xa0, element(0xa1, wire)+uint(0x9b, duration)) if in_group else element(0xa3, wire)
            groups.append((first, track, cluster(wrapped, time=first)))
            counts[("group" if in_group else "simple", selected, len(frames))] += 1
            i += take
    name = ("256-fixed" if max_frames else ("xiph", "fixed", "ebml")[mode-1])
    path = work / (name + ".mkv")
    path.write_bytes(src[:head] + element(0x18538067, info + tracks + b"".join(w for _, _, w in sorted(groups))))
    return path, {f"{kind}-{m}-{n}":c for (kind,m,n),c in sorted(counts.items())}
