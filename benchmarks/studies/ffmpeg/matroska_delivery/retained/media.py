"""Original Matroska generators from the registered FFmpeg packet and frame studies."""
from collections import Counter
import json
import struct
import subprocess

from matroska.check import block, cluster, element, lace_wire, uint
from remux.check import dump_bytes


def run(args, data=None, cwd=None):
    out = subprocess.run(args, input=data, capture_output=True, cwd=cwd, timeout=90)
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


def mixed(stock, work):
    video = work / "input.yuv"
    audio = work / "input.s16"
    srt = work / "input.srt"
    vtt = work / "input.vtt"
    video.write_bytes(bytes((i * 13 + (i // 1152) * 23) % 256 for i in range(18 * 1152)))
    audio.write_bytes(b"".join(struct.pack("<h", (i * 171 % 65536) - 32768) for i in range(24000)))
    srt.write_text("1\n00:00:00,150 --> 00:00:00,950\nFirst subtitle\n\n"
                   "2\n00:00:01,250 --> 00:00:02,700\nA second line\ncontinues here\n")
    vtt.write_text("WEBVTT\n\nchapter-a\n00:00:00.300 --> 00:00:01.000 line:25% align:start\n"
                   "Caption one\n\nchapter-b\n00:00:01.600 --> 00:00:02.800 position:50%\nCaption two\n")
    args = [stock / "ffmpeg", "-v", "error", "-y", "-f", "rawvideo", "-video_size", "32x24",
            "-pixel_format", "yuv420p", "-framerate", "6", "-i", video, "-f", "s16le", "-ar", "8000",
            "-ac", "1", "-i", audio, "-i", srt, "-i", vtt, "-map", "0:v", "-map", "1:a",
            "-map", "2:s", "-map", "3:s", "-c:v", "ffv1", "-g", "4", "-c:a", "flac", "-c:s", "copy",
            "-fflags", "+bitexact", "-flags", "+bitexact", "-write_crc32", "0", "-cluster_time_limit", "400",
            "-f", "matroska"]
    file, pipe = work / "mixed-file.mkv", work / "mixed-pipe.mkv"
    run([*args, file])
    pipe.write_bytes(run([*args, "pipe:1"]))
    return file, pipe


def wavpack(stock, source, work):
    args = [stock / "ffmpeg", "-v", "error", "-y", "-i", source, "-map", "0", "-map", "0:a:0",
            "-c", "copy", "-c:a:1", "wavpack", "-frame_size:a:1", "1024", "-fflags", "+bitexact", "-flags", "+bitexact",
            "-write_crc32", "0", "-f", "matroska"]
    file, pipe = work / "wavpack-file.mkv", work / "wavpack-pipe.mkv"
    run([*args, file])
    pipe.write_bytes(run([*args, "pipe:1"]))
    return file, pipe


def strip_headers(stock, source, output, unknown=False):
    raw = source.read_bytes()
    media = packet_json(stock / "ffprobe", source)
    stream, = [s["index"] for s in media["streams"] if s["codec_name"] == "flac"]
    packets = [dump_bytes(p["data"]) for p in media["packets"] if p["stream_index"] == stream]
    prefix = b"\xff"
    assert packets and all(p.startswith(prefix) for p in packets)
    settings = uint(0x4254, 3) + element(0x4255, prefix)
    compression = element(0x6d80, element(0x6240, element(0x5034, settings)))
    track, cursor = None, 0
    def tracks(a, b):
        nonlocal track
        entries = []
        for tag, start, x, y in nodes(raw, a, b):
            if tag != 0xae:
                entries.append(raw[start:y])
                continue
            fields = {k: raw[v:z] for k, _, v, z in nodes(raw, x, y)}
            if fields[0x86] == b"A_FLAC":
                track = int.from_bytes(fields[0xd7], "big")
                entries.append(element(tag, raw[x:y] + compression))
            else:
                entries.append(raw[start:y])
        return b"".join(entries)
    def block(wire):
        nonlocal cursor
        width = 9-wire[0].bit_length()
        number = int.from_bytes(wire[:width], "big") - (1 << (7*width))
        if number != track:
            return wire
        start = width + 3
        mode = (wire[start-1] >> 1) & 3
        count = wire[start] + 1 if mode else 1
        full = packets[cursor:cursor+count]
        assert len(full) == count
        assert wire[start:] == (lace_wire(full, mode) if mode else full[0])
        cursor += count
        stripped = [p[len(prefix):] for p in full]
        return wire[:start] + (lace_wire(stripped, mode) if mode else stripped[0])
    def cluster(a, b):
        items = []
        for tag, start, x, y in nodes(raw, a, b):
            if tag == 0xa3:
                items.append(element(tag, block(raw[x:y])))
            elif tag == 0xa0:
                group = [element(k, block(raw[v:z])) if k == 0xa1 else raw[u:z]
                         for k, u, v, z in nodes(raw, x, y)]
                items.append(element(tag, b"".join(group)))
            else:
                items.append(raw[start:y])
        return b"".join(items)
    (_, _, _, header_end), (segment, _, a, b) = nodes(raw, 0, len(raw))
    body = []
    for tag, start, x, y in nodes(raw, a, b):
        if tag == 0x1654ae6b:
            body.append(element(tag, tracks(x, y)))
        elif tag == 0x1f43b675:
            body.append(element(tag, cluster(x, y)))
        elif tag in (0x1549a966, 0x1254c367):
            body.append(raw[start:y])
    assert track is not None and cursor == len(packets)
    output.write_bytes(raw[:header_end] + element(segment, b"".join(body), unknown=unknown))
    return output
