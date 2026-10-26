"""Exercise input/output identity with FFmpeg file paths and inherited pipe descriptors."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def arguments(profile, source, output):
    if profile == "encode":
        return ["-f", "yuv4mpegpipe", "-i", source, "-c:v", "mpeg4", "-bf", "2", "-g", "12",
                "-q:v", "3", "-frames:v", "1", "-f", "matroska", output]
    if profile == "decode":
        return ["-i", source, "-frames:v", "1", "-pix_fmt", "yuv420p", "-f", "rawvideo", output]
    return ["-copyts", "-i", source, "-map", "0:v:0", "-c", "copy", "-f", "matroska", output]


def campaign(stock, program, folder):
    y4m = b"YUV4MPEG2 W32 H24 F25:1 Ip A1:1 C420jpeg\n" + b"".join(
        b"FRAME\n" + bytes([40 + frame]) * 768 + bytes([90]) * 192 + bytes([170]) * 192
        for frame in range(4))
    compressed = subprocess.run([stock / "ffmpeg", "-v", "error", "-i", "pipe:0", "-c:v", "mpeg4",
                                 "-threads", "1", "-f", "matroska", "pipe:1"],
                                input=y4m, stdout=subprocess.PIPE, check=True).stdout
    rows = []
    for profile in ("encode", "decode", "remux"):
        raw = y4m if profile == "encode" else compressed
        path = folder / "input"
        for spelling in ("-", "pipe:0", "pipe:", "pipe:00", "pipe:+0", "inherited-fd", "file-url",
                         "/dev/stdin", "/dev/fd", "symlink-to-fd"):
            for route in ("distinct", "same-file", "hard-link", "stdout-alias"):
                path.write_bytes(raw)
                output = folder / "out"
                output.unlink(missing_ok=True)
                if route == "hard-link":
                    os.link(path, output)
                dest = str(path) if route == "same-file" else "pipe:1" if route == "stdout-alias" else str(output)
                with path.open("rb") as source, path.open("ab") as alias:
                    label, inherited = spelling, ()
                    if spelling == "inherited-fd":
                        label, inherited = f"pipe:{source.fileno():02d}", (source.fileno(),)
                    elif spelling in ("/dev/fd", "symlink-to-fd"):
                        label, inherited = f"/dev/fd/{source.fileno()}", (source.fileno(),)
                        if spelling == "symlink-to-fd":
                            link = folder / "device-input"
                            link.unlink(missing_ok=True)
                            link.symlink_to(label)
                            label = str(link)
                    elif spelling == "file-url":
                        label = "file:" + str(path)
                    result = subprocess.run([program, "-y", *arguments(profile, label, dest)],
                                            pass_fds=inherited, stdin=subprocess.DEVNULL if inherited else source,
                                            stdout=alias if route == "stdout-alias" else subprocess.DEVNULL,
                                            stderr=subprocess.PIPE)
                if route == "distinct":
                    assert result.returncode == 0 and output.stat().st_size > 0, (profile, spelling, result.stderr)
                else:
                    assert result.returncode != 0, (profile, spelling, route)
                assert path.read_bytes() == raw, (profile, spelling, route, "input changed")
                rows.append({"profile": profile, "input": spelling, "output": route,
                             "status": result.returncode, "original_bytes_preserved": len(raw)})
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build", type=Path, required=True)
    parser.add_argument("--app", type=Path, required=True)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-av-io-") as folder:
        report = campaign(args.stock_build.resolve(), args.app.resolve(), Path(folder))
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(report)} alias and distinct-file cases preserved the complete input")
