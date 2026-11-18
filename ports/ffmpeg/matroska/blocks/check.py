# SPDX-License-Identifier: LGPL-2.1-or-later
"""Compare registered Matroska block parsing, queue ownership and frame delivery."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
import subprocess

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from matroska.blocks.build import ROOTS
from matroska.blocks.media import dump_bytes, mux, packet_json, repack, run
from matroska.delivery.media import mixed, realaudio_288
from matroska.frames.media import strip_headers, wavpack
from upstream.avclient import client_link


def client(tree, source, work):
    output = work / (source.stem + "-" + tree.name)
    cmd = client_link(tree)
    cmd[cmd.index("ffprobe_g")] = str(output)
    cmd[1:1] = ["-I" + str(tree), "-I" + str((tree / "src").resolve()),
                "-I" + str(HERE.parent / "delivery"), "-I" + str(HERE.parent / "frames"), source]
    run(cmd, cwd=tree)
    return output


def realaudio(trees, holders, work):
    results = {}
    for damaged in (False, True):
        wire, frames = realaudio_288(damaged)
        path = work / ("short-ra288.mkv" if damaged else "ra288.mkv")
        path.write_bytes(wire)
        for pipe in (False, True):
            source, stdin = ("pipe:0", wire) if pipe else (path, None)
            args = ["-v", "error", "-fflags", "+nofillin+noparse", "-show_packets", "-show_data", "-of", "json", source]
            native, vive = [subprocess.run([t / "ffprobe", *args], input=stdin, capture_output=True) for t in trees]
            assert native.returncode == vive.returncode == 0 and native.stdout == vive.stdout
            packets = json.loads(vive.stdout)["packets"]
            assert [dump_bytes(p["data"]) for p in packets] == ([] if damaged else frames)
            for output in (native, vive):
                assert (b"Corrupt int4 RM-style audio packet size" in output.stderr) == damaged
                assert b"Sanitizer" not in output.stderr and b"runtime error:" not in output.stderr
            if not damaged:
                for limit in (0, 1):
                    a, b = [run([exe, source, str(limit)], stdin) for exe in holders]
                    assert a == b
                    before, after = a.split(b"closed\n")
                    read, held = before.splitlines()
                    assert read == f"read {limit or len(frames)}".encode() and held == after.rstrip()
            results[f"{path.stem}-{'pipe' if pipe else 'file'}"] = len(packets)
    return results


def check(stock, checked, work):
    work.mkdir(parents=True, exist_ok=True)
    trees = stock, checked
    probes = [client(tree, HERE.parent / "frames/buffer_probe.c", work) for tree in trees]
    holders = [client(tree, HERE.parent / "delivery/lifetime.c", work) for tree in trees]
    controls = {}
    for name in ("delivery/alloc_check.c", "frames/ownership.c"):
        native, vive = [run([client(tree, HERE.parent / name, work)]) for tree in trees]
        assert native == vive
        controls[name] = vive.decode().strip()
    imports = {}
    for tree in trees:
        symbols = {line.split()[-1].lstrip("_") for line in
                   run(["nm", "-u", tree / "libavformat/matroskadec.o"]).decode().splitlines()}
        covered = {"vive_" + root for root in ROOTS}
        expected = covered if tree == checked else set()
        assert symbols & covered == expected, (tree, symbols & covered, expected)
        assert ("avpriv_packet_list_put" in symbols) == (tree == stock)
        imports[tree.name] = sorted(symbols & covered)
    plain, plain_pipe = mixed(stock, work)
    original, pipe_mux = mux(stock, work)
    media = packet_json(stock / "ffprobe", original)
    cases = [repack(original, media, work, mode) for mode in (1, 2, 3)]
    cases.append(repack(original, media, work, 2, max_frames=True))
    lace_variants = [path for path, _ in cases]
    laced = lace_variants[2]
    stripped = strip_headers(stock, plain, work / "strip-file.mkv")
    stripped_pipe = strip_headers(stock, plain_pipe, work / "strip-pipe.mkv", unknown=True)
    stripped_laces = strip_headers(stock, laced, work / "strip-laces.mkv")
    wv, wvpipe = wavpack(stock, plain, work)
    results = []
    for path in (plain, plain_pipe, original, pipe_mux, *lace_variants, stripped, stripped_pipe, stripped_laces, wv, wvpipe):
        for piped in (False, True):
            name, data = ("pipe:0", path.read_bytes()) if piped else (path, None)
            def compare(exes, args):
                a, b = [run([exe, *args], data) for exe in exes]
                assert a == b, (path.name, piped, args)
                return a
            programs = [t / "ffmpeg" for t in trees]
            for opts in ([], ["-fflags", "+nofillin+noparse"]):
                blob = compare([t / "ffprobe" for t in trees],
                               ["-v", "error", *opts, "-show_packets", "-show_streams", "-show_data", "-of", "json", name])
            report = json.loads(blob)
            count = len(report["packets"])
            codecs = [s["codec_name"] for s in report["streams"]]
            offsets, reused = Counter(), Counter()
            physical = compare(probes, [name]).splitlines()
            for row in physical:
                tag, s, _, offset, span, n, shared = row.split()
                if tag != b"packet":
                    continue
                i, off, total, size = map(int, (s, offset, span, n))
                if codecs[i] == "wavpack" or (path in (stripped, stripped_pipe, stripped_laces) and codecs[i] == "flac"):
                    assert off == 0 and total == size + 64 and shared == b"0", (path, row)
                    offsets[i] += 1
                elif codecs[i] != "webvtt":
                    assert off > 0 and total >= off + size, (path, row)
                if shared == b"1":
                    reused[i] += 1
            assert len(physical) == count + len(codecs)
            if path == laced:
                assert reused[0] and reused[1]
            if path == stripped_laces:
                assert reused[0] and not reused[1]
            for limit in (0, 1):
                before, after = compare(holders, [name, str(limit)]).split(b"closed\n")
                read, *held = before.splitlines()
                assert read == f"read {limit or count}".encode() and held == after.splitlines()
            copy = compare(programs, ["-v", "error", "-i", name, "-map", "0", "-c", "copy", "-fflags",
                                      "+bitexact", "-write_crc32", "0", "-f", "matroska", "pipe:1"])
            decoded = []
            for i, codec in enumerate(codecs):
                is_laced = path in (original, pipe_mux, *lace_variants, stripped_laces)
                fmt, enc, expected = {"ffv1": ("rawvideo", "rawvideo", "input.yuv"),
                    "flac": ("s16le", "pcm_s16le", "track1.s16" if is_laced else "input.s16"),
                    "wavpack": ("s16le", "pcm_s16le", "input.s16"), "pcm_s16le": ("s16le", "pcm_s16le", "track0.s16"),
                    "subrip": ("srt", "subrip", None), "webvtt": ("webvtt", "webvtt", None)}[codec]
                dest = compare(programs, ["-v", "error", "-i", name, "-map", f"0:{i}", "-c", enc, "-f", fmt, "pipe:1"])
                if expected:
                    assert dest == (work / expected).read_bytes(), (path, codec)
                else:
                    assert (b"Caption two" if codec == "webvtt" else b"continues here") in dest
                decoded.append(len(dest))
            results.append({"media": path.name, "input": "pipe" if piped else "file", "codecs": codecs,
                            "packets": count, "transformed_by_stream": dict(offsets), "same_block_as_previous": dict(reused),
                            "after_close": len(codecs), "stream_copy_bytes": len(copy), "decoded_bytes": decoded})
    return {"registered_imports": imports, "allocations": controls,
            "blocks": {path.name: layout for path, layout in cases}, "comparisons": results,
            "realaudio_packets": realaudio(trees, holders, work)}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "work", "report"):
        cli.add_argument("--" + name, type=Path, required=True)
    args = cli.parse_args()
    result = check(args.stock.resolve(), args.checked.resolve(), args.work.resolve())
    args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{len(result['comparisons'])} reads, {sum(row['packets'] for row in result['comparisons'])} packets")
