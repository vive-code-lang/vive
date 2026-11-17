"""Compare the registered Ogg Opus callback on real FFmpeg and ffprobe commands."""
import argparse
import json
from pathlib import Path
import platform
import random
import re
import shlex
import struct
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ogg.check import mutate, page, run, split, success
from ogg.registered_build import CALLBACKS, CORE, HERE, library

NONE = 2**64 - 1


def encode(stock, path, channels, frames, interval):
    data = random.Random(519 + channels).randbytes(frames * channels * 2)
    success([stock / "ffmpeg", "-v", "error", "-f", "s16le", "-ac", str(channels), "-ar", "48000",
             "-i", "pipe:0", "-c:a", "opus", "-strict", "experimental", "-b:a", "160000",
             "-bitexact", "-serial_offset", "33", "-page_duration", str(interval),
             "-metadata", "title=Field recording", "-f", "opus", path], data)
    return path.read_bytes()


def packets(wire):
    pending = bytearray()
    for p in split(wire):
        pos = 27 + p[26]
        for n in p[27:pos]:
            pending.extend(p[pos:pos+n])
            pos += n
            if n < 255:
                yield bytes(pending)
                pending.clear()


def laces(packet):
    return [255] * (len(packet) // 255) + [len(packet) % 255]


def cases(stock, folder):
    grouped = encode(stock, folder / "group.opus", 1, 8881, 1000000)
    single = encode(stock, folder / "single.opus", 2, 9119, 1)
    yield "grouped-terminal", grouped, 0, True
    yield "one-per-page", single, 0, True
    pp, gp = split(single), split(grouped)
    serial = struct.unpack_from("<I", pp[0], 14)[0]
    header = pp[0] + pp[1]
    audio = list(packets(single))[2:]
    a, b, c, d = audio[:4]
    assert len(a) > 255
    yield "continued-lookahead", (header + page(serial, 2, 0, NONE, [255], a[:255]) +
          page(serial, 3, 1, 1920, laces(a[255:]) + laces(b), a[255:] + b) +
          page(serial, 4, 4, 3501, laces(c) + laces(d), c + d)), 0, True
    yield "offset-origin", b"".join(pp[:2] + [mutate(p, 6, "<Q", struct.unpack_from("<Q", p, 6)[0] + 733)
                                               for p in pp[2:]]), 0, True
    for label, i, value in (("short-anchor", 2, 43), ("backward-granule", 3, 42),
                            ("no-stamp", 2, NONE), ("huge-granule", 3, 2**62 + 1)):
        pages = pp.copy()
        pages[i] = mutate(pages[i], 6, "<Q", value)
        yield label, b"".join(pages), 0, False
    for label, value in (("full-trim", 55), ("long-first-terminal", 16000)):
        yield label, b"".join(gp[:-1] + [mutate(gp[-1], 6, "<Q", value)]), 0, True
    bad = bytearray(pp[3])
    bad[22] ^= 1
    yield "crc-hole", b"".join(pp[:3] + [bad] + pp[4:]), 0, False
    yield "truncated-page", single[:-5], 0, False
    yield "resync", b"foreign" + single, 0, True
    fields = b"title=" + b"T" * 66000
    tags = b"OpusTags" + struct.pack("<I", 4) + b"test" + struct.pack("<II", 1, len(fields)) + fields
    yield "continued-comment", (pp[0] + page(serial, 1, 0, NONE, [255] * 255, tags[:65025]) +
          page(serial, 2, 1, 0, laces(tags[65025:]), tags[65025:]) +
          b"".join(mutate(p, 18, "<I", i + 3) for i, p in enumerate(pp[2:]))), 0, True
    for name, body in (("zero-packet", b""), ("truncated-count", b"\x83"),
                       ("invalid-padding", b"\x83\x41\x05z"), ("zero-frames", b"\x83\0")):
        yield name, header + page(serial, 2, 4, 120, laces(body), body), 0, False
    for label, items in (("corrupt-first-toc", [b"\x83", a]),
                         ("corrupt-lookahead-toc", [a, b"\x83", b])):
        yield label, (header + page(serial, 2, 0, 1920, sum((laces(p) for p in items), []),
                                    b"".join(items)) +
                      page(serial, 3, 4, 2720, laces(c), c)), 0, False
    for label, version in (("future-minor-header", 15), ("unsupported-major-header", 16)):
        head = bytearray(next(packets(single)))
        head[8] = version
        yield label, page(serial, 0, 2, 0, laces(head), head) + b"".join(pp[1:]), 0, False
    for label, tag in (("empty-tags", b"OpusTags"), ("wrong-header", b"NonOpus!"),
                       ("short-tags", b"OpusTag")):
        yield label, pp[0] + page(serial, 1, 0, 0, laces(tag), tag) + b"".join(pp[2:]), 0, False
    # Native AVStream ownership is exercised by an in-band ID and metadata
    # update between ordinary audio packets, and by a second physical stream.
    ident = next(packets(single))
    title = b"title=Take two"
    tags = b"OpusTags" + struct.pack("<I", 4) + b"test" + struct.pack("<II", 1, len(title)) + title
    group = [ident, tags, c, d]
    yield "in-band-headers", (header + page(serial, 2, 0, 1920, laces(a) + laces(b), a + b)
          + page(serial, 3, 4, 3501, sum((laces(p) for p in group), []), b"".join(group))), 0, True
    multiplex = success([stock / "ffmpeg", "-v", "error", "-i", folder / "group.opus", "-i",
                         folder / "single.opus", "-map", "0:a", "-map", "1:a", "-c", "copy",
                         "-bitexact", "-serial_offset", "84", "-f", "ogg", "pipe:1"])
    yield "multiple-serials", multiplex, 1, True


def observe(exe, args, data):
    p = run([exe, "-v", "error", *args], data)
    assert p.returncode >= 0 and b"Sanitizer" not in p.stderr and b"runtime error:" not in p.stderr, p.stderr
    return p.returncode, p.stdout, re.sub(rb"0x[0-9a-fA-F]+(?=\])", b"CONTEXT", p.stderr)


def preskip_mutant(out, checked, native, cc, runtime):
    source = out / "source/ogg/registered.vive"
    source.parent.mkdir(parents=True, exist_ok=True)
    opus = source.parent.parent / "opus"
    if not opus.exists():
        opus.symlink_to(HERE.parent / "opus", target_is_directory=True)
    orig = (HERE / "registered.vive").read_text()
    assert orig.count("cursor = anchor - pre") == 1
    source.write_text(orig.replace("cursor = anchor - pre", "cursor = anchor + pre"))
    archive = library(out / "link", native, cc, runtime, source)
    make = success(["make", "-snW", "libavformat/libavformat.a", "-C", checked, "V=1", "ffprobe_g"])
    recipe, = [shlex.split(line) for line in make.decode().splitlines() if " -o ffprobe_g " in line]
    recipe[recipe.index("-lvive_oggopus")] = str(archive)
    exe = out / "ffprobe"
    recipe[recipe.index("ffprobe_g")] = str(exe)
    subprocess.run(recipe, cwd=checked, check=True)
    return exe


def qualify(stock, checked, mutant=None, restored=None):
    refs = ["vive_" + entry for entry in CALLBACKS]
    instrumentation = {}
    for role, tree, expected in (("stock", stock, []), ("checked", checked, refs)):
        banner = success([tree / "ffprobe", "-version"]).decode().splitlines()[0]
        assert banner.startswith("ffprobe version 8.1.1 "), banner
        imports = success(["nm", "-u", tree / "libavformat/oggparseopus.o"]).decode().splitlines()
        assert sorted(line.split()[-1].lstrip("_") for line in imports if line.split() and line.split()[-1].lstrip("_").startswith("vive_")) == sorted(expected)
        instrumentation[role] = {"asan": any("__asan_init" in line for line in imports),
                                 "ubsan": any("__ubsan_handle" in line for line in imports)}
    rows = []
    mutation = None
    with tempfile.TemporaryDirectory() as td:
        folder = Path(td)
        streams = list(cases(stock, folder))
        if restored:
            streams.extend(("transferred-" + p.stem, p.read_bytes(), 0, False)
                           for p in sorted(restored.iterdir()) if p.suffix in (".ogg", ".opus"))
        for name, wire, track, decode in streams:
            path = folder / (name + ".ogg")
            path.write_bytes(wire)
            for transport in ("file", "pipe"):
                arg = path if transport == "file" else "pipe:0"
                data = None if transport == "file" else wire
                probe = ["-threads", "1", "-f", "ogg", "-select_streams", f"a:{track}", "-show_packets",
                         "-show_streams", "-show_data", "-of", "json", arg]
                record = {"case": name, "transport": transport}
                base = ["-threads", "1", "-f", "ogg", "-i", arg, "-map", f"0:a:{track}"]
                commands = [("ffprobe", "packets", probe), ("ffmpeg", "copy", base + ["-c", "copy", "-f", "data", "pipe:1"])]
                if decode:
                    commands.append(("ffmpeg", "pcm", base + ["-c", "pcm_s16le", "-f", "s16le", "pipe:1"]))
                for tool, key, args in commands:
                    a, b = [observe(tree / tool, args, data) for tree in (stock, checked)]
                    assert a == b, (name, transport, key, a[0], b[0], a[2][:400], b[2][:400])
                    if key == "packets":
                        packet_list = json.loads(a[1]).get("packets", [])
                        record[key] = len(packet_list)
                        record["probe_exit"] = a[0]
                        if name == "grouped-terminal":
                            first, last = packet_list[0], packet_list[-1]
                            record["first_pts"] = first["pts"]
                            record["skip"] = first["side_data_list"][0]["skip_samples"]
                            record["discard"] = last["side_data_list"][0]["discard_padding"]
                            assert record["first_pts"] == -record["skip"] < 0 and record["discard"] > 0
                        if name == "in-band-headers":
                            kinds = [s["side_data_type"] for p in packet_list for s in p.get("side_data_list", [])]
                            assert "Strings Metadata" in kinds and kinds.count("Skip Samples") >= 2
                            record["side_data"] = kinds
                        if name == "one-per-page" and transport == "file":
                            seek = ["-read_intervals", "0.06%0.10,0.02%0.04", *args]
                            original, candidate = [observe(tree / tool, seek, data) for tree in (stock, checked)]
                            assert original == candidate and original[0] == 0
                            positions = [p["pts"] for p in json.loads(original[1])["packets"]]
                            assert any(x > y for x, y in zip(positions, positions[1:]))
                            record["seek_pts"] = positions
                        if mutant and name == "one-per-page" and transport == "file":
                            m = observe(mutant, args, data)
                            changed = json.loads(m[1])["packets"][0]["pts"]
                            original = packet_list[0]["pts"]
                            assert m[0] == a[0] == 0 and changed != original
                            mutation = {"case": name, "original_pts": original, "mutant_pts": changed}
                    else:
                        record[key + "_bytes"] = len(a[1])
                        record[key + "_exit"] = a[0]
                    if decode:
                        assert a[0] == 0, (name, key, a[2])
                rows.append(record)
    return {"ffmpeg": "8.1.1", "upstream": "239f2c733de417201d7ad3b3b8b0d9b63285b2b1",
            "host": platform.system() + " " + platform.machine(), "callback": "ff_opus_codec.packet",
            "candidate_imports": refs, "stock_imports": [], "oggparseopus_instrumentation": instrumentation,
            "mutated_pre_skip": mutation, "cases": rows}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "report"):
        p.add_argument("--" + arg, type=Path, required=True)
    p.add_argument("--mutation-dir", type=Path, help="build ffprobe with an altered Vive pre-skip calculation")
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=CORE / "runtime")
    p.add_argument("--compiler-revision", help="revision used to build nativeC and its runtime")
    p.add_argument("--cc", default="cc")
    p.add_argument("--restored", type=Path, help="include pre-existing reference Ogg files")
    args = p.parse_args()
    checked = args.checked.resolve()
    mutant = preskip_mutant(args.mutation_dir.resolve(), checked, args.native_c.resolve(), args.cc,
                            args.runtime.resolve()) if args.mutation_dir else None
    result = qualify(args.stock.resolve(), checked, mutant, args.restored)
    result["compiler_revision"] = args.compiler_revision
    args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(len(result["cases"]), "file/pipe packet comparisons")
