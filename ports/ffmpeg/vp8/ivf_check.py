"""Exercise public IVF stream, packet, automatic-BSF and trailer behavior."""
import argparse
import json
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ivf_build import HERE, NAMES, ROOT, library
from registered_check import input_pixels
from qoi_upstream_check import link_line


def run(args, data=None):
    p = subprocess.run(args, input=data, capture_output=True, timeout=30)
    if p.returncode < 0 or b"Sanitizer" in p.stderr or b"runtime error:" in p.stderr:
        raise AssertionError((args, p.returncode, p.stderr))
    return p


def probe(build, source, forced=False):
    settings = ["-f", "ivf"] if forced else []
    data = None if isinstance(source, Path) else source
    path = source if data is None else "pipe:0"
    p = run([build / "ffprobe", "-v", "error", *settings, "-show_streams", "-show_packets",
             "-show_data", "-show_entries", "stream=codec_name,codec_tag_string,width,height,time_base,"
             "duration_ts,nb_frames:packet=size,pos,pts,dts,duration,flags,data", "-of", "json", path], data)
    return p.returncode, json.loads(p.stdout or b"{}")


def remux(build, source, output):
    args = [build / "ffmpeg", "-v", "verbose", "-f", "ivf", "-i",
            source if isinstance(source, Path) else "pipe:0", "-map", "0:v", "-c", "copy",
            "-f", "ivf", "-y", output or "pipe:1"]
    p = run(args, None if isinstance(source, Path) else source)
    if p.returncode:
        raise AssertionError((args, p.returncode, p.stderr[-2000:]))
    return (output.read_bytes() if output else p.stdout,
            re.findall(rb"Automatically inserted bitstream filter '([^']+)'", p.stderr))


def decode(encoder, data):
    p = run([encoder, "-v", "error", "-xerror", "-threads", "1", "-f", "ivf", "-i", "pipe:0",
             "-f", "rawvideo", "-pix_fmt", "yuv420p", "pipe:1"], data)
    if p.returncode:
        raise AssertionError(p.stderr)
    return p.stdout


def timeline(data):
    pos = 32
    rows = []
    while pos < len(data):
        size, pts = struct.unpack_from("<IQ", data, pos)
        assert pos + 12 + size <= len(data)
        rows.append((pos, pts, data[pos + 12:pos + 12 + size]))
        pos += 12 + size
    return rows


def api(build, work, runtime, cc, checked):
    work.mkdir(exist_ok=True)
    flags = ["-O1", "-g", "-std=c11", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
             "-fno-omit-frame-pointer", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src",
             "-I", HERE, "-I", runtime]
    objs = []
    sources = [HERE / "ivf_api.c", *(build / ("src/libavformat/" + n + ".c") for n in ("ivfdec", "ivfenc"))]
    if checked:
        sources.extend(build.parent / "link" / (name + ".c") for name in NAMES)
    for src in sources:
        obj = work / (src.stem + ".o")
        host = ["-include", HERE / "ivf_vive.h"] if checked and src.parent == build.parent / "link" else []
        subprocess.run([cc, *flags, *host, "-c", src, "-o", obj], check=True)
        objs.append(obj)
    args = [x for x in link_line(build) if x != "-Qunused-arguments" and
            not (x.startswith("fftools/") and x.endswith(".o"))]
    args[0] = cc
    exe = work / "api"
    i = args.index("ffmpeg_g")
    args[i:i+1] = [exe, *objs, "-fsanitize=address,undefined"]
    subprocess.run(args, cwd=build, check=True)
    p = run([exe])
    assert p.returncode == 0, (p.returncode, p.stderr)
    (work / "observations.txt").write_bytes(p.stdout)
    return p.stdout


def altered(work, build, entry, original, replacement, tool, native, runtime, cc):
    folder = work / entry
    folder.mkdir(exist_ok=True)
    src = folder / "ivf.vive"
    text = (HERE / "ivf.vive").read_text()
    assert text.count(original) == 1
    src.write_text(text.replace(original, replacement))
    shutil.copyfile(HERE / "ivf_callbacks.vive", folder / "ivf_callbacks.vive")
    lib = library(folder, native, cc, runtime, source=folder)
    target = tool + "_g"
    lines = subprocess.check_output(["make", "-snW", "libavformat/libavformat.a", "V=1", target],
                                    cwd=build, text=True).splitlines()
    line, = (s for s in lines if f" -o {target} " in s)
    args = shlex.split(line)
    args[args.index("-lvive_ivf")] = lib
    args[args.index(target)] = folder / tool
    subprocess.run(args, cwd=build, check=True)
    return folder


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", required=True, type=Path)
    cli.add_argument("--checked", required=True, type=Path)
    cli.add_argument("--work", required=True, type=Path)
    cli.add_argument("--encoder", default="ffmpeg", help="Independent encoder and software decoder for all three codecs")
    cli.add_argument("--native-c", required=True, type=Path)
    cli.add_argument("--runtime", type=Path, default=ROOT / "core/runtime")
    cli.add_argument("--core-revision")
    cli.add_argument("--cc", default="cc")
    cli.add_argument("--results", required=True, type=Path)
    a = cli.parse_args()
    work = a.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    builds = (a.stock.resolve(), a.checked.resolve())
    report = {"ffmpeg_revision": "239f2c733de417201d7ad3b3b8b0d9b63285b2b1",
              "core_revision": a.core_revision, "api_compiler": run([a.cc, "--version"]).stdout.decode().splitlines()[0],
              "encoder": run([a.encoder, "-version"]).stdout.decode().splitlines()[0],
              "imports": {}, "streams": [], "errors": []}
    for mode, build in zip(("stock", "checked"), builds):
        imports = {}
        for unit, names in (("ivfdec", NAMES[:3]), ("ivfenc", NAMES[3:])):
            symbols = run(["nm", "-u", build / f"libavformat/{unit}.o"]).stdout.decode()
            imports[unit] = [name for name in NAMES if "vive_" + name in symbols]
            assert imports[unit] == (list(names) if mode == "checked" else [])
        report["imports"][mode] = imports
    observed = [api(b, work / f"api-{i}", a.runtime.resolve(), a.cc, bool(i)) for i, b in enumerate(builds)]
    assert observed[0] == observed[1]
    rows = observed[0].splitlines()
    report["public_avio"] = {"probe_prefixes": sum(row.startswith(b"probe ") for row in rows),
                             "read_cases": sum(row.startswith(b"read ") for row in rows),
                             "write_cases": sum(row.startswith(b"write ") for row in rows),
                             "buffers": [1, 7, 32], "read_fragment": 3, "injected_failure_after": [3, 12, 24, 35, 45, 72],
                             "direct": [False, True], "seekable_output": [False, True], "equal_observation_rows": len(rows)}
    encoders = (("vp8", "libvpx", [], b"VP80", None),
                ("vp9", "libvpx-vp9", ["-row-mt", "0", "-cpu-used", "4"], b"VP90", b"vp9_superframe"),
                ("av1", "libaom-av1", ["-cpu-used", "8", "-lag-in-frames", "0"], b"AV01", b"av1_metadata"))
    frames, w, h = 7, 37, 29
    for codec, encoder, opts, tag, filter_name in encoders:
        path = work / (codec + ".ivf")
        p = run([a.encoder, "-v", "error", "-f", "rawvideo", "-pix_fmt", "yuv420p",
                 "-s", f"{w}x{h}", "-r", "12", "-i", "pipe:0", "-c:v", encoder,
                 "-threads", "1", "-g", "4", "-b:v", "180k", *opts, "-y", "-f", "ivf", path],
                input_pixels(w, h, frames))
        assert p.returncode == 0, (codec, p.stderr)
        encoded = path.read_bytes()
        assert encoded[8:12] == tag and len(timeline(encoded)) == frames
        expected_pixels = decode(a.encoder, encoded)
        assert len(expected_pixels) == frames * (w * h + 2 * ((w + 1) // 2) * ((h + 1) // 2))
        for source in (path, encoded):
            s0, s1 = (probe(build, source) for build in builds)
            assert s0 == s1 and s0[0] == 0, (codec, s0, s1)
            packets = s0[1]["packets"]
            assert [int(x["size"]) for x in packets] == [len(x[2]) for x in timeline(encoded)]
        output_modes = []
        for name in ("file", "pipe"):
            outcomes = [remux(b, path if name == "file" else encoded,
                              work / f"{codec}-out-{i}.ivf" if name == "file" else None)
                        for i, b in enumerate(builds)]
            assert outcomes[0] == outcomes[1], (codec, name)
            output, filters = outcomes[0]
            assert filters == ([] if filter_name is None else [filter_name]), (codec, name, filters)
            disk_count = int.from_bytes(output[24:28], "little")
            assert disk_count == (frames if name == "file" else 0xffffffff)
            assert len(timeline(output)) == frames and decode(a.encoder, output) == expected_pixels
            output_modes.append({"destination": name, "file_bytes": len(output), "header_count": disk_count,
                                 "inserted_filters": [s.decode() for s in filters]})
        report["streams"].append({"codec": codec, "frames": frames, "size": [w, h], "time_base": "1/12",
                                  "decoded_bytes": len(expected_pixels), "remux": output_modes})
        if codec == "vp8":
            original = bytearray(encoded)
    first = timeline(original)[0]
    variant = lambda pos, data: original[:pos] + data + original[pos + len(data):]
    for label, example, force in (
        ("bad magic via probe", variant(0, b"bad!"), False),
        ("bad magic explicit IVF", variant(0, b"bad!"), True),
        ("short header", original[:19], True), ("zero scale", variant(20, bytes(4)), True),
        ("unknown fourcc", variant(8, b"XUNK"), True), ("no packets", original[:32], True),
        ("short packet header", original[:37], True), ("zero payload", variant(32, bytes(4))[:44], True),
        ("oversized signed packet length", variant(32, b"\xff" * 4), True),
        ("short final packet", original[:-11], True),
        ("high timestamp bits", variant(first[0] + 4, struct.pack("<Q", (1 << 39) + 37)), True),
        ("unknown pipe count", variant(24, b"\xff" * 4), True),
    ):
        s0, s1 = (probe(build, example, force) for build in builds)
        assert s0 == s1, (label, s0, s1)
        report["errors"].append({"case": label, "exit": s0[0], "packets": len(s0[1].get("packets", []))})
    checked = builds[1]
    kwargs = (a.native_c.resolve(), a.runtime.resolve(), a.cc)
    no_probe = altered(work, checked, "ivf_probe", "== 0x0020000046494b44 return 1", "== 0x0020000046494b44 return 0", "ffprobe", *kwargs)
    assert probe(no_probe, bytes(original))[0] != 0
    pts = altered(work, checked, "ivf_packet_fields", "return n, t", "return n, t +% 1", "ffprobe", *kwargs)
    stock_packets = probe(builds[0], bytes(original), True)[1]["packets"]
    mutant_packets = probe(pts, bytes(original), True)[1]["packets"]
    assert [p["pts"] + 1 for p in stock_packets] == [p["pts"] for p in mutant_packets]
    trailer = altered(work, checked, "ivf_trailer", "dst.u32le[0] = count",
                      "dst.u32le[0] = (count +% 1) & 0xffffffff", "ffmpeg", *kwargs)
    output, _ = remux(trailer, bytes(original), work / "trailer-mutant.ivf")
    expected, _ = remux(builds[0], bytes(original), work / "trailer-stock.ivf")
    assert output[:24] == expected[:24] and output[28:] == expected[28:]
    assert int.from_bytes(output[24:28], "little") == len(stock_packets) + 1
    assert remux(trailer, bytes(original), None) == remux(builds[0], bytes(original), None)
    mode = altered(work, checked, "ivf_mux_mode", "    return 1\n  mode = 0", "    return 0\n  mode = 0", "ffmpeg", *kwargs)
    _, inserted = remux(mode, work / "vp9.ivf", None)
    assert not inserted
    report["source_mutations"] = {"probe": "disabled auto-detection", "packet_pts": "all seven timestamps advanced by one",
                                  "seekable_count": "eight rather than seven, identical pipe output",
                                  "vp9_mux_mode": "removed automatic vp9_superframe insertion"}
    a.results.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(report['streams'])} codecs, six byte-exact remuxes, {len(report['errors'])} header/packet cases")


if __name__ == "__main__":
    main()
