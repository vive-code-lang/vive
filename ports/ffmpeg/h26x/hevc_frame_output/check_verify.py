"""Compare decoded-picture MD5 diagnostics and frame delivery with pinned FFmpeg."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.backptr.build import recipe
from h26x.hevc_scaling.check import relink


def probe(build, out, checked):
    stem = "libavcodec/hevc/hevcdec"
    cmd = recipe(build, (build / "src").resolve() / (stem + ".c"), stem + ".o")
    obj = out.with_suffix(".o")
    for i, arg in enumerate(cmd):
        if arg.endswith(stem + ".c"):
            cmd[i] = HERE / "check_verify.c"
        elif arg.endswith(stem + ".o"):
            cmd[i] = obj
        elif arg.endswith(stem + ".d"):
            cmd[i] = out.with_suffix(".d")
    if checked:
        registered = subprocess.check_output(["nm", "-u", build / (stem + ".o")], text=True)
        if "vive_hevc_verify_picture" not in registered:
            raise ValueError(f"{build} does not select the Surface picture hash")
    subprocess.run(cmd, cwd=build, check=True)
    relink(build, obj, out, probe=True)
    return subprocess.check_output([out]).splitlines()


def picture_hashes(data):
    """Locate the original payload octets of each MD5, skipping emulation prevention."""
    markers = list(re.finditer(b"\x00\x00(?:\x00)?\x01", data))
    for i, mark in enumerate(markers):
        first = mark.end()
        stop = markers[i + 1].start() if i + 1 < len(markers) else len(data)
        if stop < first + 2 or (data[first] >> 1) & 63 not in (39, 40):
            continue
        offsets = []
        zeros = 0
        for j in range(first + 2, stop):
            if zeros == 2 and data[j] == 3:
                zeros = 0
                continue
            offsets.append(j)
            zeros = min(2, zeros + 1) if data[j] == 0 else 0
        pos = 0
        while pos + 1 < len(offsets):
            fields = []
            for _ in range(2):
                value = 0
                while pos < len(offsets):
                    byte = data[offsets[pos]]
                    value += byte
                    pos += 1
                    if byte != 255:
                        break
                fields.append(value)
            kind, size = fields
            if size > len(offsets) - pos:
                break
            if kind == 132 and size in (17, 49) and data[offsets[pos]] == 0:
                yield offsets[pos + 1:pos + size]
            pos += size


def decode(build, stream, explode):
    mode = "crccheck+explode" if explode else "crccheck"
    command = [build / "ffmpeg", "-v", "debug", "-xerror", "-threads", "1",
               "-err_detect", mode, "-f", "hevc", "-i", stream,
               "-map", "0:v:0", "-threads", "1", "-c:v", "rawvideo", "-bitexact",
               "-f", "framecrc", "-"]
    result = subprocess.run(command, capture_output=True)
    marker = b"Verifying checksum for frame with POC "
    messages = [line.split(marker, 1)[1] for line in result.stderr.splitlines() if marker in line]
    return result.returncode, result.stdout, messages


def compare_decoders(stock, checked, source, work):
    data = source.read_bytes()
    checksums = list(picture_hashes(data))
    if not checksums:
        raise ValueError(f"{source.name} has no decoded-picture MD5 SEI")
    # A byte above 3 stays outside the emulation-prevention alphabet after this edit.
    offset = next(index for index in checksums[0] if data[index] > 3)
    damaged = work / ("corrupt-" + source.name)
    damaged.write_bytes(data[:offset] + bytes([data[offset] ^ 1]) + data[offset + 1:])
    for path, explode in ((source, False), (damaged, False), (damaged, True)):
        reference = decode(stock, path, explode)
        actual = decode(checked, path, explode)
        if reference != actual:
            raise AssertionError(f"{source.name}, corrupt={path == damaged}, explode={explode}: "
                                 f"stock exit {reference[0]}, Surface {actual[0]}, "
                                 f"stock messages {reference[2][:2]}, Surface {actual[2][:2]}")
        status, frames, messages = reference
        mismatches = sum(b"mismatching checksum" in line for line in messages)
        if path == source:
            assert status == 0 and frames and messages and mismatches == 0
        elif explode:
            assert status != 0 and mismatches > 0
        else:
            assert status == 0 and frames and mismatches > 0
        print(f"{source.name}: corrupt={path == damaged} explode={explode} exit={status}, "
              f"{len(messages)} picture checks and {mismatches} mismatches")


def check(stock, checked, streams):
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        old = probe(stock, work / "stock", False)
        new = probe(checked, work / "surface", True)
        if old != new:
            pair = next(((a, b) for a, b in zip(old, new) if a != b), (old[-1:], new[-1:]))
            raise AssertionError(f"private verify_md5 mismatch: {pair}")
        print(f"{len(old) // 2} synthetic picture hash diagnostics and statuses matched")
        for stream in streams:
            compare_decoders(stock, checked, stream, work)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--checked", type=Path, required=True)
    parser.add_argument("streams", nargs="+", type=Path, help="HEVC streams with decoded-picture MD5 SEI")
    args = parser.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.streams)
