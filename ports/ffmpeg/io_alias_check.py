"""Exercise input/output identity with FFmpeg file paths and inherited pipe descriptors."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from png_check import png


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
    expected = subprocess.check_output([stock / "ffmpeg", "-v", "error", "-i", "pipe:0", "-frames:v", "1",
                                        "-pix_fmt", "yuv420p", "-f", "rawvideo", "pipe:1"], input=compressed)
    for spelling in ("-", "pipe:0"):
        # Image autodetection inspects stdin before handing this stream to libavformat.
        raw = subprocess.check_output([program, *arguments("decode", spelling, "pipe:1")], input=compressed)
        assert raw == expected
        rows.append({"profile": "decode", "input": spelling, "output": "anonymous-pipe",
                     "status": 0, "decoded_bytes": len(raw)})
    refused = subprocess.run([program, *arguments("decode", "-", "pipe:1")], input=b"unrecognized stream",
                             capture_output=True)
    assert refused.returncode == 1 and b"open input:" in refused.stderr and not refused.stdout
    rows.append({"profile": "decode", "input": "malformed-pipe", "output": "anonymous-pipe",
                 "status": refused.returncode, "decoded_bytes": 0})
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


def image_sequences(stock, program, root):
    cases = []
    for layout, spelling, indexes, literal in (
            ("sequence", "frame-%%-%02d.png", (2, 3, 4), False),
            ("sequence-and-literal", "frame-%d.png", (2, 3, 4), True),
            ("sparse", "frame-%d.png", (0, 1, 2, 4, 5), False),
            ("literal", "frame-%d.png", (), True)):
        directory = root / layout
        directory.mkdir()
        pattern = directory / spelling
        originals = {directory / (spelling % i): png(8, 5, 2, 8, 0, 0, i)[0] for i in indexes}
        if literal:
            originals[pattern] = png(8, 5, 2, 8, 0, 0, 79)[0]
        for file, raw in originals.items():
            file.write_bytes(raw)
        command = ["-i", pattern, "-frames:v", "1", "-c:v", "qoi", "-f", "image2pipe"]
        expected = subprocess.run([stock / "ffmpeg", "-v", "error", *command, "pipe:1"],
                                  stdout=subprocess.PIPE, check=True).stdout
        assert expected.startswith(b"qoif")
        last = directory / (spelling % indexes[-1]) if indexes else pattern
        for route in ("pipe", "distinct-existing", "later-member", "hard-link", "symlink", "redirected-stdout"):
            dest = directory / "out"
            dest.unlink(missing_ok=True)
            if route == "hard-link":
                os.link(last, dest)
            elif route == "symlink":
                dest.symlink_to(last)
            elif route == "distinct-existing":
                dest.write_bytes(b"previous output")
            output = last if route == "later-member" else "pipe:1" if route in ("pipe", "redirected-stdout") else dest
            with last.open("ab") as redirect:
                result = subprocess.run([program, "-y", *command, output], stderr=subprocess.PIPE,
                                        stdout=redirect if route == "redirected-stdout" else subprocess.PIPE)
            if route in ("pipe", "distinct-existing"):
                assert result.returncode == 0, (layout, route, result.stderr)
                assert (result.stdout if route == "pipe" else dest.read_bytes()) == expected
            else:
                assert result.returncode != 0, (layout, route)
            assert all(file.read_bytes() == raw for file, raw in originals.items()), (layout, route)
            cases.append({"profile": "qoi-image-sequence", "input": layout, "output": route,
                          "status": result.returncode, "preserved_files": len(originals)})
        if layout == "sparse":
            for name, n, should_write in (("missing-member", 3, False), ("after-last-member", 6, True)):
                output = directory / (spelling % n)
                result = subprocess.run([program, "-y", *command, output], stderr=subprocess.PIPE)
                assert (result.returncode == 0) == should_write, (name, result.stderr)
                assert output.exists() == should_write, (name, result.stderr)
                if should_write:
                    assert output.read_bytes() == expected
                assert all(file.read_bytes() == raw for file, raw in originals.items())
                cases.append({"profile": "qoi-image-sequence", "input": layout, "output": name,
                              "status": result.returncode, "preserved_files": len(originals)})
            hole = directory / (spelling % 3)
            dangling = directory / "missing-target"
            dangling.symlink_to(hole)
            result = subprocess.run([program, "-y", *command, dangling], stderr=subprocess.PIPE)
            assert result.returncode and dangling.is_symlink() and not hole.exists(), result.stderr
            cases.append({"profile": "qoi-image-sequence", "input": layout, "output": "dangling-link-to-hole",
                          "status": result.returncode, "preserved_files": len(originals)})
            # Creating a differently named output must not bring a missing input to life.
            target = directory / "new.qoi"
            subdir = directory / "links"
            subdir.mkdir()
            for route, links in (("one-hop-input", [hole]), ("two-hop-input", [hole, subdir / "next"])):
                hole.unlink(missing_ok=True)
                for link, dest in zip(links, [*links[1:], target]):
                    link.symlink_to(os.path.relpath(dest, link.parent))
                result = subprocess.run([program, "-y", *command, target], stderr=subprocess.PIPE)
                assert result.returncode and not target.exists(), (route, result.stderr)
                assert all(link.is_symlink() and not link.exists() for link in links), route
                assert all(file.read_bytes() == raw for file, raw in originals.items()), route
                cases.append({"profile": "qoi-image-sequence", "input": layout, "output": route,
                              "status": result.returncode, "preserved_files": len(originals)})
            out = directory / "unrelated.qoi"
            result = subprocess.run([program, "-y", *command, out], stderr=subprocess.PIPE)
            assert result.returncode == 0 and out.read_bytes() == expected, result.stderr
            assert not target.exists() and not hole.exists()
            cases.append({"profile": "qoi-image-sequence", "input": layout, "output": "unrelated-to-hole",
                          "status": result.returncode, "preserved_files": len(originals)})
    return cases


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build", type=Path, required=True)
    parser.add_argument("--app", type=Path, required=True)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-av-io-") as folder:
        stock, app, root = args.stock_build.resolve(), args.app.resolve(), Path(folder)
        report = campaign(stock, app, root) + image_sequences(stock, app, root)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(report)} alias and distinct-file cases preserved the complete input")
