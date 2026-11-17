"""Compare FFmpeg filter timing, reconfiguration, option loading and live control."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile


def qoi(width, height, index):
    pixels = b"".join(bytes((0xfe, (x * 13 + index) & 255, (y * 17 + index) & 255, (x * 7 + index) & 255))
                      for y in range(height) for x in range(width))
    return b"qoif" + struct.pack(">IIBB", width, height, 3, 0) + pixels + b"\0" * 7 + b"\1"


def interactive(executable, work, source, tail):
    args = [executable, "-hide_banner", "-nostats", "-debug_ts", "-re", *source, "-vf", "hflip", *tail]
    with subprocess.Popen(args, cwd=work, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
        prefix = bytearray()
        for line in proc.stderr:
            prefix.extend(line)
            if b"filter_raw -> pts:" in line:
                break
        else:
            raise ValueError(f"{executable} completed before a frame reached hflip")
        payload, remainder = proc.communicate(b"call -1 ping\n")
        log = bytes(prefix) + remainder
        if proc.returncode or b"Command reply for stream -1: ret:0" not in log or b"pong from:hflip" not in log:
            raise ValueError(("interactive control stream", proc.returncode, log))
        return payload


def run(stock, candidate, work):
    pixels = bytes(((i // 96) * 31 + (i % 96) * 3) & 255 for i in range(96 * 40))
    (work / "in.rgb").write_bytes(pixels)
    (work / "empty.rgb").write_bytes(b"")
    (work / "width").write_text("4")
    (work / "pixel-formats.bin").write_bytes(struct.pack("=i", 2))
    for i, (w, h) in enumerate(((8, 4), (8, 4), (10, 6), (10, 6), (8, 4))):
        (work / f"frame{i:02d}.qoi").write_bytes(qoi(w, h, i))

    files = [stock, candidate]
    rows = []
    raw = ["-f", "rawvideo", "-pixel_format", "rgb24", "-video_size", "8x4"]
    source = [*raw, "-framerate", "7", "-i", "in.rgb"]
    encoder = ["-c:v", "rawvideo", "-threads", "1", "-pix_fmt", "rgb24"]
    dest = ["-f", "rawvideo", "pipe:1"]
    quiet = ["-nostdin", "-hide_banner", "-nostats"]

    def compare(name, args, level="error", success=True, size=None, message=b"", mentions=None, timing=False):
        results = [subprocess.run([exe, *quiet, "-loglevel", level, *args], cwd=work, capture_output=True)
                   for exe in files]
        a, b = results
        if a.returncode != b.returncode or (a.returncode == 0) != success or a.stdout != b.stdout:
            raise ValueError((name, a.returncode, b.returncode, len(a.stdout), len(b.stdout), a.stderr, b.stderr))
        if size is not None and len(a.stdout) != size:
            raise ValueError((name, "output bytes", len(a.stdout), size))
        row = {"case": name, "status": b.returncode, "bytes": len(b.stdout)}
        if timing:
            def stamps(log):
                return re.findall(rb"filter -> pts:([^\n]+)", log), log.count(b"*** dropping frame"), len(re.findall(rb"\*\*\* [0-9]+ dup!", log))
            one, two = (stamps(p.stderr) for p in results)
            if one != two or len(two[0]) != 40 or not b.stdout:
                raise ValueError((name, "adjusted timestamps or duplicate/drop counts differ", one, two))
            row.update(filtered_pts=len(two[0]), drop_events=two[1], dup_events=two[2])
        elif level == "error":
            if re.sub(rb"0x[0-9a-fA-F]+", b"ADDR", a.stderr) != re.sub(rb"0x[0-9a-fA-F]+", b"ADDR", b.stderr):
                raise ValueError((name, a.stderr, b.stderr))
        if message:
            counts = [p.stderr.count(message) for p in results]
            if counts[0] != counts[1] or not counts[0] or (mentions is not None and counts[0] != mentions):
                raise ValueError((name, message, counts))
        rows.append(row)

    timing_cases = [
        ("passthrough", [], ["-fps_mode", "passthrough"]),
        ("cfr-increase", [], ["-r", "13", "-fps_mode", "cfr"]),
        ("cfr-decrease", [], ["-r", "3", "-fps_mode", "cfr"]),
        ("cfr-offset", ["-copyts", "-itsoffset", "2.3"], ["-r", "11/2", "-fps_mode", "cfr"]),
        ("vfr-offset", ["-copyts", "-itsoffset", "-1.3"], ["-enc_time_base", "2/11", "-fps_mode", "vfr"]),
        ("vscfr", [], ["-r", "11000/1001"]),
        ("cfr-threshold", [], ["-r", "9/2", "-frame_drop_threshold", "0.85", "-fps_mode", "cfr"]),
        ("filter-timebase", [], ["-enc_time_base", "filter", "-fps_mode", "passthrough"]),
        ("demux-timebase", [], ["-enc_time_base", "demux", "-fps_mode", "passthrough"]),
        ("explicit-timebase", [], ["-enc_time_base", "1001/30000", "-fps_mode", "passthrough"]),
        ("maximum-rate", [], ["-fpsmax", "4", "-fps_mode", "cfr"]),
    ]
    for name, prefix, options in timing_cases:
        compare(name, ["-debug_ts", *prefix, *source, "-vf", "hflip", *encoder, *options, *dest], level="verbose", timing=True)

    image_source = ["-framerate", "5", "-c:v", "qoi", "-f", "image2", "-i", "frame%02d.qoi"]
    scaled = ["-fps_mode", "passthrough", "-vf", "scale=8:4,hflip", *encoder, *dest]
    compare("resolution-change", [*image_source, *scaled], "info", size=480, message=b"Reconfiguring filter graph", mentions=2)
    compare("drop-changed", ["-drop_changed", "1", *image_source, *scaled], "info", size=288,
            message=b"Total changed input frames dropped : 2", mentions=1)
    compare("empty-before-configuration", [*raw, "-i", "empty.rgb", *scaled], "info", size=0,
            message=b"No filtered frames for output stream", mentions=1)

    option_cases = [
        ("text-option", ["-vf", "scale=/w=width:h=4"], True, b"", len(pixels) // 2),
        ("absent-text-option", ["-vf", "scale=/w=absent:h=4"], False, b"Error loading value", 0),
        ("unknown-file-option", ["-vf", "scale=/not_an_option=width"], False, b"Error applying option", 0),
        # The native buffersink accepts this binary option. The graph then
        # reports its zero output pads; an absent file fails during loading.
        ("binary-option", ["-filter_complex", "[0:v]buffersink=/pix_fmts=pixel-formats.bin", "-map", "0:v"],
         False, b"zero outputs", 0),
        ("absent-binary-option", ["-filter_complex", "[0:v]buffersink=/pix_fmts=absent", "-map", "0:v"],
         False, b"Cannot open file", 0),
    ]
    for name, args, success, message, size in option_cases:
        compare(name, [*source, *args, *encoder, *dest], success=success, size=size, message=message)

    live_source = [*raw, "-framerate", "20", "-i", "in.rgb"]
    a, b = (interactive(exe, work, live_source, [*encoder, *dest]) for exe in files)
    if a != b or len(b) != len(pixels):
        raise ValueError(("live ping", len(a), len(b)))
    rows.append({"case": "live-filter-command", "status": 0, "bytes": len(b)})
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-filter-processing-") as scratch:
        rows = run(args.stock.resolve(), args.candidate.resolve(), Path(scratch))
    report = json.dumps(rows, indent=2)
    if args.report:
        args.report.write_text(report + "\n")
    print(report)
