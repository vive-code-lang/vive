"""Compare ordinary Matroska Cues through libavformat, FFprobe and checked byte views."""
import argparse
import ctypes
import json
from pathlib import Path
import platform
import shlex
import struct
import sys
import subprocess
from runpy import run_path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.seek.native_build import CORE, HERE, ROOTS, library
from upstream.avclient import client_link

helpers = run_path(str(HERE.parent / "check.py"))
element, uint, block, cluster = (helpers[k] for k in ("element", "uint", "block", "cluster"))


def corpus(footer):
    head = element(0x1a45dfa3, element(0x4282, b"matroska"))
    info = element(0x1549a966, uint(0x2ad7b1, 1000000))
    numbers = (3, 9)
    tracks = element(0x1654ae6b, b"".join(
        element(0xae, uint(0xd7, n) + uint(0x73c5, n) + uint(0x83, 2) + element(0x86, b"A_PCM/INT/LIT") +
                element(0xe1, uint(0x9f, 1) + uint(0x6264, 16) + element(0xb5, struct.pack(">f", 8000))))
        for n in numbers))
    groups = []
    for t in range(0, 601, 100):
        packets = []
        for dt in (0, 20, 40):
            for n in numbers:
                payload = struct.pack("<80h", *(10 * t + dt + n + i for i in range(80)))
                packets.append(element(0xa3, block(n, dt, 0x80, payload)))
        groups.append(cluster(b"".join(packets), t))

    def cues(base):
        points = []
        for i, g in enumerate(groups):
            positions = []
            for n in numbers:
                if n == 9 and i % 2:
                    continue
                positions.append(element(0xb7, uint(0xf7, n) + element(0xf1, base.to_bytes(4, "big"))))
            points.append(element(0xbb, uint(0xb3, i * 100) + b"".join(positions)))
            base += len(g)
        return element(0x1c53bb6b, b"".join(points))

    def seekhead(pos):
        return element(0x114d9b74, element(0x4dbb, element(0x53ab, bytes.fromhex("1c53bb6b")) +
                                          element(0x53ac, pos.to_bytes(4, "big"))))

    metadata = info + tracks
    body = b"".join(groups)
    if footer:
        base = len(metadata) + len(seekhead(0))
        content = seekhead(base + len(body)) + metadata + body + cues(base)
    else:
        base = len(metadata) + len(cues(0))
        content = metadata + cues(base) + body
    return head + element(0x18538067, content)


def run(args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, stderr=subprocess.PIPE, timeout=30)


def api(tree, tmp):
    exe = tmp / ("seek-packets-" + tree.name)
    flags = client_link(tree)
    flags[flags.index("ffprobe_g")] = str(exe)
    flags[1:1] = ["-I" + str(tree), "-I" + str((tree / "src").resolve()), str(HERE / "packets.c")]
    subprocess.run(flags, cwd=tree, check=True)
    return exe


def mutant(tree, tmp, native, runtime, cc):
    path = tmp / "index.vive"
    source = (HERE / "index.vive").read_text()
    branch = "if back == 0"
    assert source.count(branch) == 1
    path.write_text(source.replace(branch, "if back != 0"))
    archive = library(tmp / "mutant", native, cc, runtime, path)
    lines = run(["make", "-snW", "libavformat/libavformat.a", "V=1", "ffprobe_g"], tree).decode().splitlines()
    args, = [shlex.split(line) for line in lines if " -o ffprobe_g " in line]
    executable = tmp / "ffprobe-mutant"
    args[args.index("ffprobe_g")] = str(executable)
    args[args.index("-lvive_mkvseek")] = str(archive)
    subprocess.run(args, cwd=tree, check=True)
    return executable


def checked_view(link, tmp, cc):
    shared = tmp / "mkv_seek.so"
    obj = tmp / "mkv_seek_packet.o"
    obj.write_bytes(run(["ar", "-p", link / "libvive_mkvseek.a", obj.name]))
    subprocess.run([cc, "-shared", obj, "-o", shared], check=True)
    f = ctypes.CDLL(str(shared)).vive_mkv_seek_packet
    word = ctypes.c_uint64
    f.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t, word,
                  *([ctypes.POINTER(word)] * 4)]
    f.restype = ctypes.c_bool
    return f


def check(stock, checked, work, native, runtime, cc):
    work.mkdir(parents=True, exist_ok=True)
    covered = {"vive_" + name for name in ROOTS}
    for tree, expected in ((stock, set()), (checked, covered)):
        assert run([tree / "ffprobe", "-version"]).splitlines()[0].startswith(b"ffprobe version 8.1.1 ")
        undefined = run(["nm", "-u", tree / "libavformat/matroskadec.o"]).decode().splitlines()
        assert {line.split()[-1].lstrip("_") for line in undefined} & covered == expected
    controls = [api(tree, work) for tree in (stock, checked)]
    changed = mutant(checked, work, native, runtime, cc)
    lookup = checked_view(checked.parent / "link", work, cc)
    records = []
    clips = []
    repeated = []
    mutation = None
    for name in ("front-cues", "seekhead-footer"):
        wire = corpus(name == "seekhead-footer")
        src = work / (name + ".mkv")
        src.write_bytes(wire)
        for stream, number in enumerate((3, 9)):
            for tick in (0, 75, 100, 175, 200, 325, 600):
                time = f"{tick / 1000:.3f}"
                observed = {}
                for flags, method in ((1, "frame"), (0, "frame"), (1, "file"), (5, "frame")):
                    pair = [run([exe, src, str(stream), str(tick), str(flags), method]) for exe in controls]
                    assert pair[0] == pair[1], (name, stream, tick, flags, method)
                    rows = pair[0].splitlines()
                    assert rows[0] == b"seek 0" and len(rows) > 1, (name, stream, tick, flags, method)
                    first = rows[1].split()
                    observed[method + "-" + str(flags)] = (int(first[0]), int(first[1]), int(first[5]))
                    # The mapped profile resolves a preceding cue on a PCM track
                    # and compares its physical position, timestamp and bytes.
                    if flags == 1 and method == "frame":
                        outs = [ctypes.c_uint64() for _ in range(4)]
                        text = time.encode()
                        assert lookup(wire, len(wire), text, len(text), number, *(ctypes.byref(w) for w in outs)), (name, stream, tick)
                        pos, off, span, stamp = (w.value for w in outs)
                        assert pos == int(first[0]) and stamp == int(first[1]) and wire[off:off+span] == bytes.fromhex(first[6].decode()), (name, stream, tick, pos, stamp, first[:6])
                interval = time + "%+#4"
                args = ["-v", "error", "-read_intervals", interval, "-select_streams", f"a:{stream}",
                        "-show_packets", "-show_data", "-show_streams", "-of", "json", src]
                outputs = [run([tree / "ffprobe", *args]) for tree in (stock, checked)]
                assert outputs[0] == outputs[1], (name, stream, interval)
                p = json.loads(outputs[0])["packets"]
                if name == "seekhead-footer" and stream == 0 and tick == 175:
                    mutated = json.loads(run([changed, *args]))["packets"]
                    assert p[0]["pts"] != mutated[0]["pts"]
                    mutation = {"interval": interval, "original_first_pts": p[0]["pts"], "mutated_first_pts": mutated[0]["pts"]}
                records.append({"case": name, "stream_index": stream, "track_number": number, "target_ticks": tick,
                                "mapped_pos_pts_size": list(observed["frame-1"]),
                                "api_first_pos_pts_size": observed, "ffprobe_pts": [x["pts"] for x in p]})
            intervals = "0.325%+#2,0.075%+#2,0.600%+#2"
            args = ["-v", "error", "-read_intervals", intervals, "-select_streams", f"a:{stream}",
                    "-show_packets", "-show_data", "-of", "json", src]
            r = [run([tree / "ffprobe", *args]) for tree in (stock, checked)]
            assert r[0] == r[1]
            stamps = [p["pts"] for p in json.loads(r[0])["packets"]]
            assert any(a > b for a, b in zip(stamps, stamps[1:]))
            repeated.append({"case": name, "stream_index": stream, "intervals": intervals, "pts": stamps})
            args = ["-v", "error", "-ss", "0.175", "-i", src, "-map", f"0:a:{stream}",
                    "-t", "0.1", "-c", "copy", "-f", "data", "pipe:1"]
            data = [run([tree / "ffmpeg", *args]) for tree in (stock, checked)]
            assert data[0] == data[1] and data[0], (name, stream)
            clips.append({"case": name, "stream_index": stream, "encoded_bytes": len(data[0])})
    return {"ffmpeg": "8.1.1", "upstream": "239f2c733de417201d7ad3b3b8b0d9b63285b2b1",
            "host": platform.system() + " " + platform.machine(), "candidate_imports": sorted(covered),
            "stock_imports": [], "source_direction_mutant": mutation, "cases": records,
            "repeated_intervals": repeated, "ffmpeg_clips": clips}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "work", "report"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=CORE / "runtime")
    p.add_argument("--cc", default="cc")
    p.add_argument("--compiler-revision")
    args = p.parse_args()
    record = check(args.stock.resolve(), args.checked.resolve(), args.work.resolve(),
                   args.native_c.resolve(), args.runtime.resolve(), args.cc)
    record["compiler_revision"] = args.compiler_revision
    args.report.write_text(json.dumps(record, indent=2) + "\n")
    print(len(record["cases"]), "paired FFprobe intervals and public per-stream seek groups")
