"""Check MOV color callbacks and real HEIF ICC, MOV and MP4 color metadata."""
import argparse
from collections import Counter
from pathlib import Path
import json
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ENTRIES = "stream=codec_name,color_primaries,color_transfer,color_space,color_range:stream_side_data_list"


def direct(stock, vive):
    rows = []
    for build in (stock, vive):
        subprocess.run(["make", "-j3", "-f", "Makefile", "-f", HERE / "probe.mk", "mov-color-probe"],
                       cwd=build, check=True)
        rows.append(subprocess.check_output([build / "mov-color-probe"]).splitlines())
    for old, new in zip(*rows, strict=True):
        if old != new:
            raise AssertionError(f"stock {old!r}\nSurface {new!r}")
    for unit, roots in (("mov", ("mov_color_read",)), ("movenc", ("mov_color_select", "mov_color_write"))):
        symbols = subprocess.check_output(["nm", "-u", vive / f"libavformat/{unit}.o"], text=True)
        if any("vive_" + r not in symbols for r in roots):
            raise AssertionError(unit)
    return Counter(row.split(b" ",1)[0].decode() for row in rows[0] if row.startswith((b"read ",b"write ")))


def boxes(data):
    """The qualifier only inspects well-formed, finite color boxes in its media corpus."""
    values = []
    for m in re.finditer(rb"colr(nclc|nclx|prof)", data):
        start = m.start() - 4
        n = int.from_bytes(data[start:m.start()], "big")
        if start >= 0 and n >= 12 and start + n <= len(data):
            values.append((m.group(1), data[m.end():start + n]))
    return values


def files(stock, vive, samples, directory):
    icc = samples / "heif/gain_map_tmap.heic"
    color = samples / "mkv/hdr10tags-both.mkv"
    source_profiles = {data for kind, data in boxes(icc.read_bytes()) if kind == b"prof"}
    if not source_profiles: raise AssertionError("missing ICC profile in HEIF source")
    cases = ((icc, "mp4", "+prefer_icc", False, b"prof"), (icc, "mov", "+prefer_icc", False, b"prof"),
             (icc, "mp4", None, False, b"nclx"), (color, "mov", None, False, b"nclc"),
             (color, "mp4", "+write_colr+prefer_icc", False, b"nclx"),
             (color, "mov", "+write_colr", True, b"nclc"))
    report = {}
    for source, fmt, flags, unspecified, expected in cases:
        results = []
        for build in (stock, vive):
            name = directory / f"{build.name}.{fmt}"
            options = ["-movflags", flags] if flags else []
            if unspecified: options.extend(("-color_primaries", "2", "-color_trc", "2", "-colorspace", "2"))
            subprocess.run([build / "ffmpeg", "-v", "error", "-nostdin", "-y", "-i", source, "-map", "0:v:0",
                            "-c:v", "copy", "-map_metadata", "-1", "-fflags", "+bitexact", *options,
                            "-f", fmt, name], check=True)
            metadata = subprocess.check_output([build / "ffprobe", "-v", "error", "-show_entries", ENTRIES,
                                                "-select_streams", "v:0", "-of", "json", name])
            crc = subprocess.check_output([build / "ffmpeg", "-v", "error", "-nostdin", "-xerror", "-i", name,
                                          "-map", "0:v:0", "-f", "framecrc", "-"])
            results.append((name.read_bytes(), metadata, crc))
        key = f"{source.name} → {fmt} {flags or 'default'}"
        if results[0] != results[1]: raise AssertionError(key)
        image, metadata, crc = results[0]
        output_boxes = boxes(image)
        if [typ for typ,_ in output_boxes] != [expected]: raise AssertionError((key,output_boxes[:1]))
        side = [d["side_data_type"] for d in json.loads(metadata)["streams"][0].get("side_data_list",[])]
        if expected == b"prof" and (output_boxes[0][1] not in source_profiles or "ICC Profile" not in side):
            raise AssertionError(f"{key}: original HEIF profile lost")
        frames = sum(row.startswith(b"0,") for row in crc.splitlines())
        if not frames: raise AssertionError(key)
        report[key] = {"box":expected.decode(), "payload_bytes":len(output_boxes[0][1]), "file_bytes":len(image), "frames":frames}
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("vive",type=Path)
    p.add_argument("--samples",type=Path)
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    stock,vive=a.stock.resolve(),a.vive.resolve()
    result={"callbacks":direct(stock,vive)}
    if a.samples:
        with TemporaryDirectory() as temp:
            result["native_files"]=files(stock,vive,a.samples,Path(temp))
    print(json.dumps(result))
    if a.report: a.report.write_text(json.dumps(result,indent=2)+"\n")
