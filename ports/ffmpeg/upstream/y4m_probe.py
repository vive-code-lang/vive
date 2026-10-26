"""Prove routing and refusal in the registered n8.1.1 Y4M format callbacks."""
import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from y4m_build import CORE, ENTRIES, OUT, ffmpeg_link
from reference import RELEASE, REVISION


def configurations(out):
    builds = {}
    for mode in ("stock", "vive"):
        configs = {}
        for tool in ("ffmpeg", "ffprobe"):
            lines = subprocess.check_output([out / mode / tool, "-version"], text=True).splitlines()
            assert lines[0].startswith(f"{tool} version {RELEASE} "), lines[0]
            configs[tool] = shlex.split(next(line.removeprefix("configuration: ") for line in lines
                                             if line.startswith("configuration: ")))
        assert configs["ffmpeg"] == configs["ffprobe"], configs
        builds[mode] = configs["ffmpeg"]
    extra = ["--enable-version3", "--enable-libvive-y4m", f"--extra-cflags=-I{HERE}",
             f"--extra-ldflags=-L{out / 'link'}"]
    assert builds["vive"] == builds["stock"] + extra, builds
    return {"common_flags": builds["stock"], "vive_extra_flags": [
        *extra[:2], "--extra-cflags=-I<upstream>", "--extra-ldflags=-L<out>/link"]}


def registration(build, patched):
    names = {}
    for unit in ("yuv4mpegdec", "yuv4mpegenc"):
        obj = build / "libavformat" / (unit + ".o")
        nm = subprocess.check_output(["nm", "-u", obj], text=True)
        symbols = {line.split()[-1].lstrip("_") for line in nm.splitlines() if line.split()}
        names[unit] = sorted(sym for sym in symbols if sym.startswith("vive_y4m_"))
    expected = sorted("vive_y4m_" + s for s in ENTRIES) if patched else []
    assert sorted(set().union(*names.values())) == expected, names
    return names


def relink(build, temp):
    # Let FFmpeg supply the original driver, static library order and system
    # libraries; the test replaces only the checked archive and output name.
    link = ffmpeg_link(build)
    cc = link[0]
    objects = []
    for name in ENTRIES:
        symbol = "y4m_" + name
        obj = temp / (symbol + ".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", CORE / "runtime",
                        f"-Dvive_{symbol}=checked_{symbol}", "-c",
                        build.parent / "link" / (symbol + ".c"), "-o", obj], check=True)
        objects.append(str(obj))
    binaries = []
    for target in ("ffmpeg", "client"):
        obj, exe = temp / (target + "-shim.o"), temp / (target + "-probe")
        flags = ["-DY4M_CALLBACK_CLIENT"] if target == "client" else []
        subprocess.run([cc, "-std=c11", "-O3", "-I", HERE, "-I", build / "src", "-I", build,
                        *flags, "-x", "c", "-c", HERE / "y4m_refusal.h", "-o", obj], check=True)
        args = [arg for arg in link if target == "ffmpeg" or
                not (arg.startswith("fftools/") and arg.endswith(".o"))]
        args[args.index("ffmpeg_g")] = str(exe)
        i = args.index("-lvive_y4m")
        args.pop(i)
        i = args.index("-lavdevice")
        args[i:i] = [str(obj), *objects]
        subprocess.run(args, cwd=build, check=True)
        binaries.append(exe)
    return binaries


def invoke(command, stage=None, fault="refuse", payload=None):
    env = {**os.environ, "VIVE_Y4M_STAGE": stage or "", "VIVE_Y4M_FAULT": fault}
    proc = subprocess.run(command, input=payload, capture_output=True, env=env)
    calls = {line.split()[1].decode() for line in proc.stderr.splitlines()
             if line.startswith(b"Y4M-CALL ")}
    injected = f"Y4M-FAULT {stage} {fault}".encode() in proc.stderr
    return proc, calls, injected


def demux(client, command, path, stage=None, fault="refuse"):
    proc, calls, injected = invoke([client, command, path], stage, fault)
    assert proc.returncode == 0, proc.stderr
    return list(map(int, proc.stdout.split())), calls, injected


def mux(exe, pix_fmt, codec, data, stage=None, fault="refuse", color_range=None):
    options = ["-color_range", color_range] if color_range else []
    return invoke([exe, "-nostdin", "-hide_banner", "-v", "error", "-xerror",
                   "-f", "rawvideo", "-pixel_format", pix_fmt, "-video_size", "5x3",
                   "-framerate", "25", *options, "-i", "pipe:0", "-frames:v", "1", "-c:v", codec, *options,
                   "-threads:v", "1", "-f", "yuv4mpegpipe", "pipe:1"], stage, fault, data)


def source(temp, name, color, size, interlace="p"):
    header = f"YUV4MPEG2 W5 H3 F25:1 I{interlace} A0:0 {color}\n".encode()
    data = bytes(range(size))
    path = temp / (name + ".y4m")
    path.write_bytes(header + b"".join(b"FRAME\n" + bytes((v + i) & 255 for v in data)
                                       for i in range(4)))
    return path, len(header), data


def verify_demux(client, temp):
    path, base, data = source(temp, "supported", "C420jpeg", 27)
    size = len(data)
    expected = {"open": [0], "packet": [0, size, 0],
                "forward": [0, base + 2 * (size + 6)], "backward": [0, base + size + 6]}
    routes = {}
    for action, want in expected.items():
        result, calls, injected = demux(client, action, path)
        used = {"open": set(), "packet": {"packet"}, "forward": {"seek"}, "backward": {"seek"}}[action]
        assert result == want and calls == ({"select", "size"} | used) and not injected, (action, result, calls)
        routes[action] = sorted(calls)
    refusals = []
    for action, stage, fault in (("open", "select", "refuse"), ("open", "select", "short"),
                                 ("open", "size", "refuse"), ("open", "size", "overflow"),
                                 ("packet", "packet", "refuse"),
                                 ("forward", "seek", "refuse"), ("backward", "seek", "refuse")):
        result, calls, injected = demux(client, action, path, stage, fault)
        assert injected and result[0] < 0, (action, stage, fault, result, calls)
        if action == "packet":
            assert result[1] == 0, result
        if action in ("forward", "backward"):
            assert result[1] == base, result
        refusals.append({"callback": action, "stage": stage, "fault": fault, "code": result[0]})
    ranges = {}
    for name, value in (("LIMITED", 1), ("FULL", 2)):
        path, _, _ = source(temp, name, "C420jpeg XCOLORRANGE=" + name, size)
        result, calls, injected = demux(client, "range", path)
        assert result == [0, value] and calls == {"select", "size"} and not injected, (name, result, calls)
        result, calls, injected = demux(client, "packet", path, "packet")
        assert result[0] < 0 and result[1] == 0 and injected, (name, result, calls)
        ranges[name] = {"av_color_range": value, "packet_refusal_code": result[0]}
    fallbacks = {}
    for name, color, interlace, size in (("gray", "Cmono", "p", 15), ("422", "C422", "p", 33),
                                         ("paldv", "C420paldv", "p", 27), ("interlaced", "C420jpeg", "t", 27),
                                         ("unknown-range", "C420jpeg XCOLORRANGE=FUTURE", "p", 27)):
        path, base, _ = source(temp, name, color, size, interlace)
        for action, stage, want in (("open", "size", [0]), ("packet", "packet", [0, size, 0]),
                                    ("forward", "seek", [0, base + 2 * (size + 6)])):
            result, calls, injected = demux(client, action, path, stage)
            assert result == want and calls == {"select"} and not injected, (name, action, result, calls)
        fallbacks[name] = ["size", "packet", "seek"]
    return {"supported_calls": routes, "refusals": refusals, "ranges": ranges,
            "fallback_unreached": fallbacks}


def fate_input(client, stock):
    sample = stock / "tests/data/lavf/lavf.y4m"
    if not sample.is_file():
        subprocess.run(["make", "fate-lavf-y4m", "KEEP_FILES=1"], cwd=stock, check=True)
    with sample.open("rb") as f:
        line = f.readline()
        assert b"XCOLORRANGE=LIMITED" in line and f.readline() == b"FRAME\n", line
    payload = 352 * 288 * 3 // 2
    events = {}
    for action, want, expected in (("range", [0, 1], {"select", "size"}),
                                   ("packet", [0, payload, 0], {"select", "size", "packet"}),
                                   ("forward", [0, len(line) + 2 * (6 + payload)], {"select", "size", "seek"})):
        result, calls, injected = demux(client, action, sample)
        assert result == want and calls == expected and not injected, (action, result, calls)
        events[action] = {"calls": sorted(calls), "result": result}
    result, calls, injected = demux(client, "packet", sample, "packet")
    assert injected and result[0] < 0 and result[1] == 0, (result, calls)
    return {"target": "fate-lavf-y4m", "sample": str(sample.relative_to(stock)),
            "stream_header": line.decode().strip(), "events": events, "packet_refusal_code": result[0]}


def verify_mux(stock, vive, probe):
    data = bytes(range(27))
    routes, refusals = {}, []
    for codec in ("wrapped_avframe", "copy"):
        baseline, _, _ = mux(stock, "yuv420p", codec, data)
        native, _, _ = mux(vive, "yuv420p", codec, data)
        traced, calls, injected = mux(probe, "yuv420p", codec, data)
        stages = {"write_header", "write_frame", "range"}
        if codec == "wrapped_avframe":
            stages.add("plane")
        assert baseline.returncode == native.returncode == traced.returncode == 0, traced.stderr
        assert baseline.stdout == native.stdout == traced.stdout and traced.stdout.endswith(b"FRAME\n" + data)
        assert stages <= calls and ("plane" in calls) == (codec == "wrapped_avframe") and not injected, calls
        routes[codec] = sorted(calls)
    header = baseline.stdout.split(b"\n", 1)[0] + b"\n"
    faults = (("wrapped_avframe", "write_header", ("refuse", "zero", "short", "overflow")),
              ("wrapped_avframe", "write_frame", ("refuse", "short", "overflow")),
              ("wrapped_avframe", "plane", ("refuse", "zero", "overflow")),
              ("copy", "size", ("refuse", "short")))
    for codec, stage, modes in faults:
        for mode in modes:
            proc, calls, injected = mux(probe, "yuv420p", codec, data, stage, mode)
            assert proc.returncode and injected, (codec, stage, mode, calls, proc.stderr)
            assert proc.stdout == (b"" if stage == "write_header" else header), (codec, stage, mode, proc.stdout)
            refusals.append({"codec": codec, "stage": stage, "fault": mode,
                             "returncode": proc.returncode, "stdout_bytes": len(proc.stdout)})
    ranges = {}
    for color_range, tag in (("tv", "LIMITED"), ("pc", "FULL")):
        baseline, _, _ = mux(stock, "yuv420p", "wrapped_avframe", data, color_range=color_range)
        native, _, _ = mux(vive, "yuv420p", "wrapped_avframe", data, color_range=color_range)
        traced, calls, _ = mux(probe, "yuv420p", "wrapped_avframe", data, color_range=color_range)
        assert baseline.returncode == native.returncode == traced.returncode == 0, traced.stderr
        assert baseline.stdout == native.stdout == traced.stdout and "range" in calls, (tag, calls)
        assert traced.stdout.endswith(f" XCOLORRANGE={tag}\nFRAME\n".encode() + data)
        for mode in ("refuse", "short", "overflow"):
            proc, _, injected = mux(probe, "yuv420p", "wrapped_avframe", data, "range", mode, color_range)
            assert proc.returncode and injected and proc.stdout == b"", (tag, mode, proc)
            refusals.append({"codec": "wrapped_avframe", "stage": "range", "range": tag,
                             "fault": mode, "returncode": proc.returncode, "stdout_bytes": 0})
        ranges[tag] = sorted(calls)
    gray = bytes(range(15))
    baseline, _, _ = mux(stock, "gray", "wrapped_avframe", gray)
    assert baseline.returncode == 0 and baseline.stdout.endswith(b"FRAME\n" + gray)
    for stage in ("write_header", "range", "write_frame", "plane"):
        proc, calls, injected = mux(probe, "gray", "wrapped_avframe", gray, stage)
        assert proc.returncode == 0 and proc.stdout == baseline.stdout and not calls and not injected, (
            stage, calls, proc.stderr)
    return {"supported_calls": routes, "refusals": refusals, "ranges": ranges,
            "gray_fallback_unreached": ["write_header", "range", "write_frame", "plane"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=OUT)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    report = {"ffmpeg_release": RELEASE, "ffmpeg_source_revision": REVISION,
              "configuration": configurations(out),
              "object_references": {mode: registration(out / mode, mode == "vive")
                                    for mode in ("stock", "vive")}}
    with tempfile.TemporaryDirectory() as tmp:
        temp = Path(tmp)
        exe, client = relink(out / "vive", temp)
        report["demux"] = verify_demux(client, temp)
        report["stock_fate_input"] = fate_input(client, out / "stock")
        report["mux"] = verify_mux(out / "stock/ffmpeg", out / "vive/ffmpeg", exe)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print("Eight checked exports reached through the registered Y4M callbacks. "
          "Refusals, bad lengths and upstream fallback paths passed.")


if __name__ == "__main__":
    main()
