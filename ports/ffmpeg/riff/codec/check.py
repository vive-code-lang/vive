"""Compare original RIFF codec helpers and the real formats that use them."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def direct(build, name, out, objects):
    exe = out / name
    src = (build / "src").resolve()
    args = client_link(build)
    i = args.index("ffprobe_g")
    args[i:i + 1] = [exe, "-std=c17", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                     HERE / "probe.c", *objects]
    subprocess.run(args, cwd=build, check=True)
    trace, log = exe.with_suffix(".trace"), exe.with_suffix(".log")
    with trace.open("wb") as stdout, log.open("wb") as stderr:
        subprocess.run([exe], check=True, stdout=stdout, stderr=stderr)
    return trace.read_bytes().splitlines(), log.read_bytes()


def checked(args):
    result = subprocess.run(args, capture_output=True)
    if result.returncode:
        raise RuntimeError(f"{args} returned {result.returncode}: {result.stderr.decode(errors='replace')}")
    return result.stdout


def inspect(arms, path):
    def compare(name, args):
        old, new = (checked([arm / name, "-v", "error", *args]) for arm in arms)
        if old != new:
            raise ValueError(f"{path.name}: {name} differs for {args} ({len(old)} and {len(new)} bytes)")
        return old

    raw_probe = compare("ffprobe", ["-read_intervals", "%+#8", "-show_streams", "-show_packets",
                                    "-show_data", "-of", "json", path])
    info = json.loads(raw_probe)
    if not info.get("packets"):
        raise ValueError(f"{path.name}: no packets")
    sizes = {}
    for kind in ("video", "audio"):
        stream = next((s for s in info["streams"] if s["codec_type"] == kind), None)
        if stream is None:
            continue
        mapping = ["-nostdin", "-i", path, "-map", f"0:{stream['index']}"]
        target = (["-frames:v", "2", "-pix_fmt", "bgr24", "-f", "rawvideo"] if kind == "video" else
                  ["-frames:a", "3", "-ac", "2", "-ar", "48000", "-c:a", "pcm_s16le", "-f", "s16le"])
        data = compare("ffmpeg", [*mapping, *target, "pipe:1"])
        if not data:
            raise ValueError(f"{path.name}: no decoded {kind}")
        sizes[kind] = len(data)
    return len(info["packets"]), sizes


def media(stock, candidate, out, samples):
    arms = (stock, candidate)
    # The uncompressed inputs make the container bytes reproducible without a
    # dependency on an external encoder. Matroska's raw RGB goes through VFW.
    video, audio = out / "source.bgr24", out / "source.s16le"
    video.write_bytes(bytes((x * 17 + y * 29 + c * 41 + t * 53) & 255
                            for t in range(5) for y in range(48) for x in range(64) for c in range(3)))
    audio.write_bytes(b"".join(struct.pack("<HH", i * 277 & 65535, i * 377 & 65535) for i in range(9600)))
    formats = [
        ("avi", "rawvideo", "bgr24", "pcm_s16le", []),
        ("asf", "msmpeg4v3", "yuv420p", "wmav2", []),
        ("matroska", "rawvideo", "bgr24", "pcm_s16le", ["-allow_raw_vfw", "1"]),
        ("wtv", "mpeg2video", "yuv420p", "ac3", []),
        ("nut", "rawvideo", "bgr24", "pcm_s16le", []),
    ]
    for fmt, vcodec, pix, acodec, options in formats:
        paths = []
        for arm, role in zip(arms, ("stock", "surface")):
            dst = out / f"{role}.{fmt}"
            checked([arm / "ffmpeg", "-y", "-nostdin", "-v", "error",
                     "-f", "rawvideo", "-pixel_format", "bgr24", "-video_size", "64x48",
                     "-framerate", "25", "-i", video, "-f", "s16le", "-ar", "48000", "-ac", "2", "-i", audio,
                     "-map", "0:v", "-map", "1:a", "-fflags", "+bitexact", "-flags:v", "+bitexact",
                     "-flags:a", "+bitexact", "-metadata", "creation_time=2001-02-03T04:05:06Z",
                     "-pix_fmt", pix, "-c:v", vcodec, "-c:a", acodec, *options, "-f", fmt, dst])
            paths.append(dst)
        wire = paths[0].read_bytes()
        if wire != paths[1].read_bytes():
            raise ValueError(f"{fmt}: mux output differs; retained both files under {out}")
        if fmt == "matroska" and b"V_MS/VFW/FOURCC" not in wire:
            raise ValueError("raw RGB did not select Matroska's VFW BITMAPINFOHEADER")
        packets, sizes = inspect(arms, paths[0])
        print(f"{fmt}: {len(wire)} muxed bytes, {packets} packets, decoded {sizes}")

    for name in ("msrle/Search-RLE.avi", "asf/bug821-2.asf", "mkv/1242-small.mkv",
                 "wtv/law-and-order-partial.wtv"):
        packets, sizes = inspect(arms, samples / name)
        print(f"{name}: {packets} source packets, decoded {sizes}")


def check(stock, candidate, out, objects=(), samples=None):
    out.mkdir(parents=True, exist_ok=True)
    old, log = direct(stock, "stock-direct", out, [])
    new, new_log = direct(stock if objects else candidate, "surface-direct", out, objects)
    for a, b in zip(old, new):
        if a != b:
            raise ValueError(f"helper differs: stock {a[:220]!r} Vive {b[:220]!r}; traces in {out}")
    if len(old) != len(new) or log != new_log:
        raise ValueError(f"helper trace length or diagnostics differ; see {out}")
    print(f"{len(old)} native BMP, GUID and timing histories matched")
    if objects or stock.resolve() != candidate.resolve():
        subprocess.run([out / "surface-direct", "shorter-rebind"], stdout=subprocess.DEVNULL, check=True)
        print("Replaced bitmap data shorter than its declared payload was refused")
    if samples:
        media(stock, candidate, out, samples)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--object", action="append", type=Path, default=[])
    p.add_argument("--samples", type=Path, help="compare five muxers and read the original FATE inputs")
    args = p.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(),
          [path.resolve() for path in args.object], args.samples.resolve() if args.samples else None)
