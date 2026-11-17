"""Compare Matroska StereoMode readers and writers with the pinned stock build."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def probe(stock, vive):
    rows = []
    for build in (stock, vive):
        subprocess.run(["make", "-j3", "-f", "Makefile", "-f", HERE / "probe.mk", "mkv-stereo-probe"],
                       cwd=build, check=True)
        rows.append(subprocess.check_output([build / "mkv-stereo-probe"]).splitlines())
    for old, new in zip(*rows, strict=True):
        if old != new: raise AssertionError(f"stock {old!r}\nSurface {new!r}")
    for unit, roots in (("matroskadec", ("mkv_read_stereo", "mkv_bind_stereo")), ("matroskaenc", ("mkv_write_stereo",))):
        imports = subprocess.check_output(["nm", "-u", vive / f"libavformat/{unit}.o"], text=True)
        if any("vive_" + root not in imports for root in roots): raise AssertionError(unit)
    return {name: sum(line.startswith(name.encode() + b" ") for line in rows[0]) for name in ("read", "write")}


def containers(stock, vive, samples, directory):
    source = samples / "vp9-test-vectors/vp90-2-03-size-224x200.webm"
    output = {}
    for fmt in ("matroska", "webm"):
        for value in ("mono", "left_right", "bottom_top", "4", "anaglyph_cyan_red", "right_left", "12", "block_rl", "-1"):
            cases = []
            for build in (stock, vive):
                out = directory / f"{build.name}.{fmt}"
                res = subprocess.run([build / "ffmpeg", "-v", "error", "-nostdin", "-y", "-i", source,
                                      "-map", "0:v", "-c", "copy", "-frames:v", "5", "-fflags", "+bitexact",
                                      "-metadata:s:v:0", "stereo_mode=" + value, "-f", fmt, out], capture_output=True)
                if res.returncode:
                    msg = b"The specified stereo mode is not valid"
                    if msg not in res.stderr: raise AssertionError(res.stderr)
                    cases.append((res.returncode, res.stderr.split(msg, 1)[1].splitlines()[0]))
                    continue
                metadata = subprocess.check_output([build / "ffprobe", "-v", "error", "-show_entries",
                                                    "stream=sample_aspect_ratio:stream_side_data_list:stream_tags",
                                                    "-of", "json", out])
                crc = subprocess.check_output([build / "ffmpeg", "-v", "error", "-nostdin", "-xerror", "-i", out,
                                               "-map", "0:v:0", "-f", "framecrc", "-"])
                cases.append((0, out.read_bytes(), metadata, crc))
            if cases[0] != cases[1]: raise AssertionError(f"{fmt} {value}")
            row = cases[0]
            if row[0]:
                output[f"{fmt} {value}"] = {"status": row[0], "diagnostic": row[1].decode()}
            else:
                frames = sum(l.startswith(b"0,") for l in row[3].splitlines())
                if not frames: raise AssertionError(f"no decoded frames for {fmt} {value}")
                output[f"{fmt} {value}"] = {"bytes": len(row[1]), "frames": frames}
    return output


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path); p.add_argument("vive", type=Path)
    p.add_argument("--samples", type=Path); p.add_argument("--report", type=Path)
    a = p.parse_args()
    stock, vive = a.stock.resolve(), a.vive.resolve()
    result = {"callbacks": probe(stock, vive)}
    if a.samples:
        with TemporaryDirectory() as temp:
            result["native_files"] = containers(stock, vive, a.samples.resolve(), Path(temp))
    print(json.dumps(result))
    if a.report: a.report.write_text(json.dumps(result, indent=2) + "\n")
