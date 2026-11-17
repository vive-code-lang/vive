"""Compare registered FFmpeg 8.1.1 JPEG 2000 decoding and encoded packets."""
import argparse
import json
from pathlib import Path
import subprocess


def run(binary, args, data=None):
    proc = subprocess.run([binary, "-v", "error", "-nostdin", *args],
                          input=data, capture_output=True)
    return proc.returncode, proc.stdout, proc.stderr.decode(errors="replace")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--samples", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    results = []
    failures = []

    def compare(name, ffargs, data=None, success=True):
        ref, got = (run(binary, ffargs, data) for binary in (args.stock, args.vive))
        same = ref[:2] == got[:2] and (not success or (got[0] == 0 and bool(got[1])))
        results.append(dict(case=name, stock_exit=ref[0], vive_exit=got[0],
                            bytes=len(got[1]), equal=same))
        if not same:
            failures.append(dict(case=name, stock_stderr=ref[2], vive_stderr=got[2]))
        return got[1]

    root = args.samples / "jpeg2000"
    streams = sorted((root / "itu-iso").rglob("*.j2k"))
    if not streams:
        raise RuntimeError(f"No ISO/ITU codestreams found under {root}")
    def read(extra=()):
        return ["-threads", "1", *extra, "-c:v", "jpeg2000"]
    output = ["-map", "0:v:0", "-frames:v", "1", "-threads", "1", "-f", "framecrc", "pipe:1"]
    for path in streams:
        for flags in ((), ("-flags", "+bitexact")):
            compare(f"{path.relative_to(root)} {list(flags)}", [*read(flags), "-i", str(path), *output])
    cinema = root / "chiens_dcinema2K.mxf"
    compare("D-Cinema MXF", [*read(), "-i", str(cinema), *output])
    for lowres in (1, 2, 3):
        compare(f"reduction {lowres}", [*read(("-lowres", str(lowres))), "-i", str(streams[0]), *output])

    w, h = 75, 53
    for fmt, bytes_per_pixel in (("gray", 1), ("rgb24", 3), ("rgb48le", 6)):
        raw = bytes(((j * 37 + (j // 13) * 91 + (j >> 8)) & 255)
                    for j in range(w * h * bytes_per_pixel))
        for codec_format in ("j2k", "jp2"):
            for reversible in (0, 1):
                name = f"{fmt} {codec_format} pred={reversible}"
                ffargs = ["-threads", "1", "-f", "rawvideo", "-pixel_format", fmt, "-video_size", f"{w}x{h}",
                          "-i", "pipe:0", "-c:v", "jpeg2000", "-threads", "1", "-frames:v", "1",
                          "-format", codec_format, "-pred", str(reversible), "-tile_width", "37",
                          "-tile_height", "29", "-f", "image2pipe", "pipe:1"]
                packet = compare("packet " + name, ffargs, raw)
                compare("decode " + name, [*read(), "-f", "j2k_pipe", "-i", "pipe:0", *output], packet)
    # Exercise malformed inputs through the same demuxer and registered decoder.
    original = streams[0].read_bytes()
    for name, data in (("empty", b""), ("truncated marker", b"\xff\x4f\xff"),
                       ("truncated tile", original[:len(original)//3]), ("no SOC", bytes(47))):
        compare(name, ["-xerror", *read(), "-f", "j2k_pipe", "-i", "pipe:0", *output], data, success=False)

    args.output.write_text(json.dumps(dict(cases=results, failures=failures), indent=2)+"\n")
    print(f"{len(results)-len(failures)}/{len(results)} paired CLI cases matched")
    for failure in failures:
        print(failure)
    return bool(failures)


if __name__ == "__main__":
    raise SystemExit(main())
