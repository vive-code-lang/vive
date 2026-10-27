"""Exercise Ogg page and packet lacing in the registered FFmpeg demuxer."""
import argparse
import json
import platform
import random
import shlex
import struct
import subprocess
import tempfile
from pathlib import Path

from check import mutate, page, split, success
from registered_build import CORE, HERE, LACING, lacing_library
from registered_check import encode, laces, observe, packets, qualify


def inputs(stock, tmp):
    single = encode(stock, tmp / "opus.ogg", 2, 9119, 1)
    pp = split(single)
    serial = struct.unpack_from("<I", pp[0], 14)[0]
    a, b, c, d = list(packets(single))[2:6]
    assert min(len(a), len(b), len(c)) > 256
    header = pp[0] + pp[1]
    # The zero lace terminating a 255-byte packet has no payload of its own.
    pieces = [a[:254], b[:255], c[:256]]
    data = page(serial, 2, 0, 2880, sum((laces(p) for p in pieces), []), b"".join(pieces))
    final = page(serial, 3, 4, 3700, laces(d), d)
    yield "254-255-256", header + data + final, (0,), False
    yield "empty-page", header + page(serial, 2, 0, 2**64 - 1, [], b"") + mutate(data, 18, "<I", 3) + mutate(final, 18, "<I", 4), (0,), False
    lost = b"lost-prefix tail"
    tail = page(serial, 2, 1, 960, laces(lost) + laces(a), lost + a)
    yield "discard-continuation", header + tail + page(serial, 3, 4, 1820, laces(b), b), (0,), True
    # The last complete packet precedes the beginning of a continued one.
    front = page(serial, 2, 0, 960, laces(a) + [255], a + b[:255])
    middle = page(serial, 3, 1, 2880, laces(b[255:]) + laces(c), b[255:] + c)
    yield "granule-before-partial", header + front + middle + mutate(final, 18, "<I", 4), (0,), True
    for codec in ("flac", "vorbis"):
        p = tmp / (codec + ".ogg")
        pcm = random.Random(263).randbytes(38400)
        success([stock / "ffmpeg", "-v", "error", "-f", "s16le", "-ar", "48000", "-ac", "2",
                 "-i", "pipe:0", "-c:a", codec, "-strict", "experimental", "-bitexact",
                 "-serial_offset", "94", "-page_duration", "1", "-f", "ogg", p], pcm)
        yield codec, p.read_bytes(), (0,), True
    multiplex = success([stock / "ffmpeg", "-v", "error", "-i", tmp / "flac.ogg", "-i",
                         tmp / "vorbis.ogg", "-i", tmp / "opus.ogg", "-map", "0:a", "-map", "1:a",
                         "-map", "2:a", "-c", "copy", "-bitexact", "-serial_offset", "510",
                         "-page_duration", "1", "-f", "ogg", "pipe:1"])
    yield "multiplex-flac-vorbis-opus", multiplex, (0, 1, 2), True


def mutant(out, checked, native, runtime, cc):
    out.mkdir(parents=True, exist_ok=True)
    source = out / "lacing.vive"
    source_text = (HERE / "lacing.vive").read_text()
    original = "eq lace 255 -> step whole"
    assert source_text.count(original) == 1
    source.write_text(source_text.replace(original, "eq lace 254 -> step whole"))
    archive = lacing_library(out / "link", native, cc, runtime, source)
    make = success(["make", "-snW", "libavformat/libavformat.a", "-C", checked, "V=1", "ffprobe_g"])
    recipe, = [shlex.split(line) for line in make.decode().splitlines() if " -o ffprobe_g " in line]
    exe = out / "ffprobe"
    recipe[recipe.index("-lvive_ogglacing")] = str(archive)
    recipe[recipe.index("ffprobe_g")] = str(exe)
    subprocess.run(recipe, cwd=checked, check=True)
    return exe


def compare(stock, checked, altered=None):
    entries = ["vive_" + entry for entry in LACING]
    for tree, expected in ((stock, []), (checked, entries)):
        imports = success(["nm", "-u", tree / "libavformat/oggdec.o"]).decode().splitlines()
        assert sorted(line.split()[-1] for line in imports if "vive_" in line) == sorted(expected)
    rows, changed = [], None
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        for name, wire, tracks, decode in inputs(stock, tmp):
            path = tmp / (name + "-input.ogg")
            path.write_bytes(wire)
            for transport in ("file", "pipe"):
                src = path if transport == "file" else "pipe:0"
                via = None if transport == "file" else wire
                probe = ["-threads", "1", "-f", "ogg", "-show_packets", "-show_streams",
                         "-show_data", "-of", "json", src]
                stock_probe, candidate_probe = [observe(tree / "ffprobe", probe, via) for tree in (stock, checked)]
                assert stock_probe == candidate_probe and stock_probe[0] == 0, (name, transport, stock_probe[2])
                packets = json.loads(stock_probe[1])["packets"]
                record = {"case": name, "transport": transport, "packets": len(packets), "tracks": []}
                if name == "254-255-256" and transport == "file":
                    sizes = [int(p["size"]) for p in packets]
                    assert sizes[:3] == [254, 255, 256]
                    if altered:
                        mutation = observe(altered, probe, via)
                        actual = [int(p["size"]) for p in json.loads(mutation[1]).get("packets", [])]
                        assert actual != sizes, actual
                        changed = {"normal_sizes": sizes, "mutated_sizes": actual, "exit": mutation[0]}
                for track in tracks:
                    base = ["-threads", "1", "-f", "ogg", "-i", src, "-map", f"0:a:{track}"]
                    fields = {"stream": track}
                    commands = [("encoded", ["-c", "copy", "-f", "data", "pipe:1"])]
                    if decode:
                        commands.append(("pcm", ["-c", "pcm_s16le", "-f", "s16le", "pipe:1"]))
                    for output, extra in commands:
                        a, b = [observe(tree / "ffmpeg", base + extra, via) for tree in (stock, checked)]
                        assert a == b and a[0] == 0 and a[1], (name, transport, output, a[2], b[2])
                        if output == "encoded" and name == "254-255-256":
                            assert len(a[1]) == sum(int(p["size"]) for p in packets)
                        fields[output + "_bytes"] = len(a[1])
                    record["tracks"].append(fields)
                rows.append(record)
    return {"upstream": "239f2c733de417201d7ad3b3b8b0d9b63285b2b1",
            "host": platform.system() + " " + platform.machine(),
            "caller": "libavformat/oggdec.o", "candidate_imports": entries, "stock_imports": [],
            "changed_lacing": changed, "cases": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for n in ("stock", "checked", "report"):
        parser.add_argument("--" + n, type=Path, required=True)
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=CORE / "runtime")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--mutation-dir", type=Path)
    parser.add_argument("--restored", type=Path)
    parser.add_argument("--compiler-revision")
    args = parser.parse_args()
    stock, checked = args.stock.resolve(), args.checked.resolve()
    altered = mutant(args.mutation_dir.resolve(), checked, args.native_c.resolve(), args.runtime.resolve(), args.cc) if args.mutation_dir else None
    result = compare(stock, checked, altered)
    # Reuse the original packet-clock oracle with its registered Opus caller
    # and both native and checked lacing active.
    opus = qualify(stock, checked, restored=args.restored)
    result["opus_comparisons"] = len(opus["cases"])
    result["opus_packets"] = sum(case["packets"] for case in opus["cases"])
    result["compiler_revision"] = args.compiler_revision
    args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(len(result["cases"]), "lacing comparisons and", result["opus_comparisons"], "Opus comparisons")
