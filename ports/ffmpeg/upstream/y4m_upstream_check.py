"""Compare stock and substituted FFmpeg YUV4MPEG2 callbacks on real files and pipes."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from y4m_build import ENTRIES, OUT, ffmpeg_link
sys.path.insert(0, str(HERE.parent))
from fixtures import compare_bytes, execute, verify_reference
from reference import RELEASE, REVISION
from y4m_check import ffmpeg, planes

FATE = ("fate-lavf-y4m", "fate-seek-lavf-y4m")
MARK = b"FRAME\n"


def check_build(build, substituted):
    banner = verify_reference(build / "ffmpeg")[0]
    probe = execute([build / "ffprobe", "-version"]).decode().splitlines()[0]
    assert probe.startswith(f"ffprobe version {RELEASE} "), probe
    exports = {"vive_y4m_" + name for name in ENTRIES}
    refs = {}
    for unit in ("yuv4mpegdec", "yuv4mpegenc"):
        symbols = execute(["nm", "-u", build / "libavformat" / (unit + ".o")]).decode().splitlines()
        refs[unit] = sorted(exports & {line.split()[-1].lstrip("_") for line in symbols if line.split()})
    assert set(refs["yuv4mpegdec"] + refs["yuv4mpegenc"]) == (exports if substituted else set()), refs
    subprocess.run(["make", "-j2", *FATE, "KEEP_FILES=1"], cwd=build, check=True)
    reports = {}
    for target in FATE:
        name = target.removeprefix("fate-")
        rep = (build / "tests/data/fate" / (name + ".rep")).read_text().strip()
        assert rep.startswith(name + ":0:"), rep
        reports[target] = rep
    return {"ffmpeg": banner, "ffprobe": probe, "registered_object_references": refs, "fate": reports}


def probe(build, url, data=None, interval=None):
    fields = ("stream=width,height,pix_fmt,field_order,chroma_location,color_range,"
              "sample_aspect_ratio,r_frame_rate,avg_frame_rate,time_base,duration_ts:"
              "stream_disposition=:packet=pts,dts,duration,size,pos,data")
    result = json.loads(execute([build / "ffprobe", "-v", "error", "-f", "yuv4mpegpipe",
                        *(["-read_intervals", interval] if interval else []),
                        "-show_packets", "-show_streams", "-show_data", "-show_entries", fields,
                        "-of", "json", url], data))
    packets = result["packets"]
    for packet in packets:
        # FFprobe pads each hex row to 39 columns before the ASCII rendering.
        dump = packet["data"].splitlines()
        packet["data"] = bytes.fromhex("".join(line.split(": ", 1)[1][:39] for line in dump if line))
        packet["pos"], packet["size"] = int(packet["pos"]), int(packet["size"])
    return result["streams"][0], packets


def check_stream(builds, temp, name, header, frames, markers, expected, seek=False):
    stream = header + b"".join(tag + frame for tag, frame in zip(markers, frames, strict=True))
    path = temp / (name + ".y4m")
    path.write_bytes(stream)
    want = []
    offset = len(header)
    for tag, pixels in zip(markers, frames):
        pts = (offset - len(header)) // (len(MARK) + len(pixels))
        want.append({"pts": pts, "dts": pts, "duration": 1, "size": len(pixels),
                     "pos": offset + len(tag), "data": pixels})
        offset += len(tag) + len(pixels)
    records = {}
    for source, url, data in (("file", path, None), ("pipe", "pipe:0", stream)):
        streams = []
        for build in builds:
            info, packets = probe(build, url, data)
            for key, value in expected.items():
                assert info.get(key) == value, (name, source, key, info, value)
            assert packets == want, (name, source, "packet metadata or payload differs")
            raw = ffmpeg(build / "ffmpeg", ["-xerror", "-f", "yuv4mpegpipe", "-i", url,
                         "-map", "0:v:0", "-c:v", "copy", "-f", "rawvideo", "pipe:1"], data)
            compare_bytes(name + " demux " + source, raw, b"".join(frames))
            streams.append(info)
        assert streams[0] == streams[1], (name, source, streams)
        records[source] = streams[0]
    if seek:
        # The demuxer's backward seek from tick 4 lands on tick 3 at 25 fps.
        for build in builds:
            _, selected = probe(build, path, interval="0.16%+#1")
            assert selected == [want[3]], (name, selected)
        records["seek"] = {"interval": "0.16%+#1", "pts": want[3]["pts"], "pos": want[3]["pos"]}
    records["packets"] = [{k: v for k, v in pkt.items() if k != "data"} for pkt in want]
    return records


def check_mux(builds, path, frames, w, h, fps, sar, pix, color, loc, color_range):
    body = b"".join(MARK + frame for frame in frames)
    reports = {}
    for route in ("wrapped_avframe", "rawvideo-copy"):
        if route == "wrapped_avframe":
            flags = ["-color_range", color_range] if color_range else []
            source = ["-f", "rawvideo", "-pix_fmt", pix, "-video_size", f"{w}x{h}",
                      "-framerate", fps, *flags, "-i", "pipe:0", "-c:v", "wrapped_avframe", *flags]
            if loc:
                source += ["-chroma_sample_location", loc]
            data, aspect = b"".join(frames), "0:0"
        else:
            source = ["-f", "yuv4mpegpipe", "-i", path, "-c:v", "copy"]
            data, aspect = None, sar
        extra = {"pc":" XCOLORRANGE=FULL", "tv":" XCOLORRANGE=LIMITED"}.get(color_range,"")
        line = (f"YUV4MPEG2 W{w} H{h} F{fps.replace('/', ':')} Ip A{aspect}"
                f" C{color} XYSCSS={color.upper()}{extra}\n").encode()
        for build in builds:
            output = ffmpeg(build / "ffmpeg", ["-xerror", *source, "-map", "0:v:0", "-threads", "1",
                            "-fps_mode", "passthrough", "-f", "yuv4mpegpipe", "pipe:1"], data)
            compare_bytes(f"{path.stem} {route} mux", output, line + body)
        reports[route] = {"header": line.decode().strip(), "bytes": len(line + body)}
    return reports


def compare_formats(stock, vive, temp):
    builds = (stock, vive)
    streams, muxes = {}, {}

    def check(name, w, h, count, color, *, pix="yuv420p", loc="center", rate="25:1",
              sar="0:0", extra="", color_range=None, markers=None, header=None, seek=False):
        if pix == "yuv422p":
            size = w*h + 2*((w+1)//2)*h
            frames = [bytes((13*i + 19*j) & 255 for i in range(size)) for j in range(count)]
        else:
            frames = [planes(w, h, j) for j in range(count)]
        line = header or f"YUV4MPEG2 W{w} H{h} F{rate} Ip A{sar} C{color}{extra}\n".encode()
        fps = Fraction(rate.replace(":", "/"))
        expected = {"width": w, "height": h, "pix_fmt": pix, "field_order": "progressive",
                    "chroma_location": loc, "color_range": color_range,
                    "r_frame_rate": f"{fps.numerator}/{fps.denominator}",
                    "time_base": f"{fps.denominator}/{fps.numerator}",
                    "sample_aspect_ratio": sar if sar != "0:0" else None}
        streams[name] = check_stream(builds, temp, name, line, frames, markers or [MARK]*count, expected, seek)
        muxes[name] = check_mux(builds, temp / (name + ".y4m"), frames, w, h,
                                expected["r_frame_rate"], sar, pix, color, loc, color_range)

    check("ordinary", 16, 8, 8, "420jpeg", seek=True)
    check("odd-mpeg2", 5, 3, 4, "420mpeg2", loc="left", rate="30000:1001", sar="4:3")
    check("long-tags", 1, 1, 3, "420jpeg", rate="30000:1001",
          markers=[b"FRAME X12345678901234567890\n", MARK, b"FRAME Xextra\n"])
    assert [p["pts"] for p in streams["long-tags"]["packets"]] == [0, 3, 4]
    base = b"YUV4MPEG2  C420mpeg2 Ip XPRODUCT=fixture A4:3 H3 F60000:2002 W5 X"
    check("line-limits", 5, 3, 3, "420mpeg2", loc="left", rate="60000:2002", sar="4:3",
          header=base + b"x"*(127-len(base)) + b"\n", markers=[b"FRAME X"+b"x"*72+b"\n", MARK, MARK])
    check("paldv", 5, 3, 3, "420paldv", loc="topleft")
    check("422", 5, 3, 3, "422", loc=None, pix="yuv422p")
    check("full-range", 5, 3, 3, "420jpeg", extra=" XCOLORRANGE=FULL", color_range="pc")
    check("limited-range", 5, 3, 3, "420mpeg2", loc="left", extra=" XCOLORRANGE=LIMITED", color_range="tv")
    check("unsupported-range", 5, 3, 3, "420jpeg", extra=" XCOLORRANGE=FUTURE")
    assert streams["long-tags"]["pipe"].get("duration_ts", 0) < 0
    return {"streams": streams, "muxes": muxes}


def signed_strides(builds, temp):
    header = b"YUV4MPEG2 W5 H3 F25:1 Ip A0:0 C420mpeg2 XYSCSS=420MPEG2\n"
    body = b"".join(MARK + bytes(i*64+k*16+y*5+x for k in range(3)
                   for y in range(2 if k else 3) for x in range(3 if k else 5))
                   for i in range(3))
    for build in builds:
        link = ffmpeg_link(build)
        obj, exe = temp / "strides.o", temp / "strides"
        subprocess.run([link[0], "-std=c11", "-I", build/"src", "-I", build, "-c",
                        HERE/"y4m_strides.c", "-o", obj], check=True)
        link = [arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
        index = link.index("ffmpeg_g")
        link[index:index+1] = [str(exe), str(obj)]
        subprocess.run(link, cwd=build, check=True)
        compare_bytes("registered muxer with signed AVFrame strides", execute([exe]), header + body)
    return {"width":5, "height":3, "frames":3, "stride_cases":["positive","negative","mixed"],
            "file_bytes":len(header+body)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build", type=Path, default=OUT / "stock")
    parser.add_argument("--vive-build", type=Path, default=OUT / "vive")
    parser.add_argument("--default-build", type=Path, help="also verify the patched source with the option disabled")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    stock, vive = args.stock_build.resolve(), args.vive_build.resolve()
    report = {"ffmpeg_source_revision": REVISION,
              "stock": check_build(stock, False), "vive": check_build(vive, True)}
    fate_file = Path("tests/data/lavf/lavf.y4m")
    upstream = (stock / fate_file).read_bytes()
    compare_bytes("upstream FATE mux output", (vive / fate_file).read_bytes(), upstream)
    report["fate_file"] = {"bytes": len(upstream), "header": upstream[:upstream.index(b"\n")].decode()}
    with tempfile.TemporaryDirectory(prefix="vive-y4m-upstream-") as tmp:
        report.update(compare_formats(stock, vive, Path(tmp)))
        if args.default_build:
            default = args.default_build.resolve()
            report["patched_default"] = check_build(default, False)
            assert compare_formats(stock, default, Path(tmp)) == {
                key: report[key] for key in ("streams","muxes")}
            compare_bytes("default configuration FATE output", (default / fate_file).read_bytes(), upstream)
        builds = [stock, vive] + ([args.default_build.resolve()] if args.default_build else [])
        report["strided_avframes"] = signed_strides(builds, Path(tmp))
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Both FFmpeg builds passed {', '.join(FATE)}, {len(report['streams'])} file/pipe streams "
          f"and {2 * len(report['muxes'])} byte-exact mux cases.")


if __name__ == "__main__":
    main()
