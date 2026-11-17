"""Compare the movie and amovie source filters through their registered FFmpeg APIs."""
import argparse
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
import wave

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avfilter.linked_tests import linked_tests
from avutil.time.clients import write_matroska
from matroska.check import block, cluster, document, element, tracks, uint


def fixtures(directory, encoder):
    mono, stereo, raw = directory / "mono.wav", directory / "stereo.wav", directory / "input.yuv"
    samples = []
    for channels, path in ((1, mono), (2, stereo)):
        payload = b"".join(struct.pack("<h", (i * 419 + i // 11 + ch * 17011 + channels * 191) % 65536 - 32768)
                           for i in range(12000) for ch in range(channels))
        with wave.open(str(path), "wb") as writer:
            writer.setparams((channels, 2, 8000, 0, "NONE", ""))
            writer.writeframes(payload)
        samples.append(payload)
    raw.write_bytes(bytes((j * 23 + (j // 32 + i) * 17 + i * i) % 256
                          for i in range(12) for j in range(32 * 32 * 3 // 2)))
    mixed = directory / "tracks.mkv"
    command = [encoder, "-v", "error", "-nostdin", "-i", mono, "-i", stereo,
               "-f", "rawvideo", "-pixel_format", "yuv420p", "-video_size", "32x32",
               "-framerate", "8", "-i", raw, "-map", "2:v", "-map", "0:a", "-map", "1:a",
               "-c:a", "copy", "-c:v", "mpeg4", "-threads:v", "1", "-g", "8", "-bf", "2",
               "-q:v", "3", "-fflags", "+bitexact", "-flags:v", "+bitexact", mixed]
    subprocess.run(command, check=True)
    # MPEG-4 VOP type 2 is a B-picture. The decoder must retain later pictures
    # past the packet that supplied them and deliver the final ones at EOF.
    if not any(packet and packet[0] >> 6 == 2 for packet in mixed.read_bytes().split(b"\0\0\1\xb6")[1:]):
        raise ValueError("the movie fixture has no reordered pictures")
    gap = directory / "gap.mkv"
    write_matroska(gap, [2301, 2304, 2307, 3208, 3211, 3199, 3202])
    # One well-formed PCM packet precedes an odd-length packet; a subtitle
    # shares the file so selection can also exercise unsupported media.
    damaged = directory / "damaged.mkv"
    pcm = tracks(a=1, include_video=False, rate=8000)
    subtitle = element(0xae, uint(0xd7, 2) + uint(0x83, 17) + element(0x86, b"S_TEXT/UTF8"))
    packets = [(1, 0, bytes(1600)), (2, 0, b"text"), (1, 100, b"!"), (1, 200, bytes(1600))]
    blocks = b"".join(element(0xa3, block(track, at, 0x80, data)) for track, at, data in packets)
    damaged.write_bytes(document(pcm + subtitle, cluster(blocks, time=0), scale=1000000))
    return mono, mixed, gap, damaged, samples


def run(executable, graph, streams, muxer, *, limit=None, extra=()):
    labels = [f"movie{i}" for i in range(len(streams))]
    command = [executable, "-nostdin", "-v", "verbose", "-filter_complex_threads", "1", "-copyts",
               *extra, "-filter_complex", graph + "".join("[" + x + "]" for x in labels)]
    for x in labels:
        command += ["-map", "[" + x + "]"]
    if "v" in streams:
        command += ["-c:v", "rawvideo", "-threads:v", "1", "-fps_mode", "passthrough"]
    if "a" in streams:
        command += ["-c:a", "pcm_s16le"]
    if limit:
        command += ["-frames:" + streams[0], str(limit)]
    return subprocess.run([*command, "-f", muxer, "pipe:1"], capture_output=True)


def compare(stock, candidate, graph, streams, muxer, **kwargs):
    a, b = (run(exe, graph, streams, muxer, **kwargs) for exe in (stock, candidate))
    for result in (a, b):
        if result.returncode:
            raise RuntimeError(f"{graph}, {muxer}: exit {result.returncode}\n{result.stderr.decode()}")
    if a.stdout != b.stdout:
        first = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y),
                     min(len(a.stdout), len(b.stdout)))
        raise ValueError(f"{graph}, {muxer}: first mismatch at byte {first}, lengths {len(a.stdout)}/{len(b.stdout)}")
    return a, b


def check(stock, candidate, directory, encoder):
    mono, mixed, gap, damaged, (pcm1, pcm2) = fixtures(directory, encoder)
    # A regular input and the movie filter share the decoder. These independently
    # selected frames check that the source drains all twelve display pictures.
    video = subprocess.check_output([stock, "-v", "error", "-i", mixed, "-map", "0:v", "-c:v",
                                     "rawvideo", "-threads:v", "1", "-fps_mode", "passthrough",
                                     "-f", "rawvideo", "pipe:1"])
    if len(video) != 12 * 32 * 32 * 3 // 2:
        raise ValueError(f"direct decoder returned {len(video)} video bytes")
    source, wav, clock = f"movie=filename={mixed}", f"amovie=filename={mono}", f"amovie=filename={gap}"
    cases = [
        (source, "v", video, None),
        (source + ":s=dv:dec_threads=2", "v", video, None),
        (f"amovie=filename={mixed}", "a", pcm1, None),
        (f"amovie=filename={mixed}:si=2", "a", pcm2, None),
        (source + ":streams=da2", "a", pcm2, None),
        (source + ":s=a", "a", pcm1, None),
        (f"amovie=filename={mixed}:s=v", "v", video, None),
        (wav + ":f=wav:format_opts=probesize=4096", "a", pcm1, None),
        (wav + ":sp=0.25", "a", pcm1[2000 * 2:], None),
        (wav + ":loop=2", "a", pcm1 * 2, None),
        (source + ":loop=0", "v", (video * 2)[:15 * 1536], 15),
        (clock, "a", bytes(7 * 276), None),
        (clock + ":discontinuity=0.02", "a", bytes(7 * 276), None),
    ]
    outputs = records = 0
    frames = {}
    for graph, kind, expected, limit in cases:
        a, _ = compare(stock, candidate, graph, kind, "s16le" if kind == "a" else "rawvideo", limit=limit)
        if a.stdout != expected:
            raise ValueError(f"{graph}: got {len(a.stdout)} bytes, expected {len(expected)}")
        a, b = compare(stock, candidate, graph, kind, "framecrc", limit=limit)
        rows = [line for line in a.stdout.splitlines() if re.match(rb"^\d+,", line)]
        if not rows:
            raise ValueError(f"{graph}: no frame records")
        frames[graph] = rows
        if graph.endswith(":s=a") and not all(b"Ambiguous stream specifier" in p.stderr for p in (a, b)):
            raise ValueError("ambiguous audio selection lost its diagnostic")
        records += len(rows)
        outputs += 2

    for spec, order in (("0+1+2", "vaa"), ("2+0+1", "ava"), ("a+a", "aa")):
        a, _ = compare(stock, candidate, source + ":s=" + spec, order, "framecrc")
        rows = [line for line in a.stdout.splitlines() if re.match(rb"^\d+,", line)]
        if {int(line.split(b",", 1)[0]) for line in rows} != set(range(len(order))):
            raise ValueError(f"{spec}: incomplete set of output streams")
        records += len(rows)
        outputs += 1
    if frames[clock] == frames[clock + ":discontinuity=0.02"]:
        raise ValueError("the discontinuity fixture did not affect timestamps")

    broken = f"amovie=filename={damaged}"
    refusals = [
        (broken, "a", b"Invalid PCM packet", ()),
        (broken + ":s=s", "a", b"matched a subtitle stream", ()),
        (broken + ":s=0++", "a", b"Internal bug", ()),
        (clock + ":sp=9223372036854", "a", b"seek value overflow", ()),
        ("amovie", "a", b"No filename", ()),
        (f"amovie=filename={directory / 'absent.wav'}", "a", b"Failed to avformat_open_input", ()),
        (source + ":s=0+1:loop=2", "v", b"Loop with several streams", ()),
        (source + ":s=0+0", "v", b"already used", ()),
        (source + ":s=57", "v", b"did not match any stream", ()),
        (source + ":s=dv20", "v", b"No video stream", ()),
        (source + ":s=bad!", "v", b"Invalid stream specifier", ()),
        (source + ":sp=-1", "v", b"out of range", ()),
        (wav + ",aformat=sample_fmts=flt", "a", b"conversion", ("-noauto_conversion_filters",)),
        (source + ",format=pix_fmts=gray", "v", b"conversion", ("-noauto_conversion_filters",)),
    ]
    for graph, kind, diag, extra in refusals:
        a, b = (run(exe, graph, kind, "framecrc", extra=extra) for exe in (stock, candidate))
        if a.returncode <= 0 or a.returncode != b.returncode or a.stdout != b.stdout or any(
                diag not in p.stderr for p in (a, b)):
            raise ValueError(f"{graph}: refusal {a.returncode}/{b.returncode}:\n{a.stderr.decode()}\n{b.stderr.decode()}")
        if graph == broken and not any(row.startswith(b"0,") for row in a.stdout.splitlines()):
            raise ValueError("the malformed packet must follow a decoded audio frame")

    observed = []
    for exe in (stock, candidate):
        client, = linked_tests(exe.resolve().parent, directory, [HERE / "command_test.c"])
        observed.append(subprocess.check_output([client, mono]))
    if observed[0] != observed[1]:
        raise ValueError("direct seek, duration, or post-seek frames differ")
    rows = observed[0].splitlines()
    print(f"{outputs} matching public outputs, {records} frame records, 12 reordered video pictures, "
          f"{len(refusals)} matching refusals, {sum(not r.startswith(b'frame ') for r in rows)} matching "
          f"command results and {sum(r.startswith(b'frame ') for r in rows)} matching post-command frames")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--fixture-ffmpeg", type=Path,
                        help="FFmpeg with rawvideo input, MPEG-4 encoding, and Matroska muxing (default: stock)")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check(args.stock, args.candidate, Path(work), args.fixture_ffmpeg or args.stock)
