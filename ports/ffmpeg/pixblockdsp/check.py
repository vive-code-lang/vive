"""Compare the registered pixel readers, encoded packets and decoded planes with FFmpeg."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def probe(build, path):
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE.parent / "h26x/service_check.mk",
                    f"CHECK_SOURCE={HERE / 'check.c'}", f"CHECK_LIB={build / 'libavcodec/libavcodec.a'}",
                    f"CHECK_OUT={path}", path], cwd=build, check=True)
    return subprocess.check_output([path])


def media(stock, candidate, work, codec):
    high = codec == "dnxhd"
    width, height, frames = (256, 144, 3) if high else (96, 64, 12)
    pixel = "yuv422p10le" if high else "yuv420p"
    src = bytearray()
    for t in range(frames):
        for plane in range(3):
            for y in range(height if high or plane == 0 else height // 2):
                for x in range(width if plane == 0 else width // 2):
                    v = (x + t * 3) * 19 ^ (y - t * 2) * 71 ^ (x // 13 + y // 7 + t + plane) * 117
                    if high:
                        src.extend((v & 1023).to_bytes(2, "little"))
                    else:
                        src.append(v & 255)
    demux = "dnxhd" if high else "mpegvideo"
    opts = ["-profile:v", "dnxhr_hqx"] if high else ["-g", "7", "-bf", "2", "-q:v", "5"]
    common = ["-nostdin", "-v", "error", "-threads", "1"]
    encode = [*common, "-f", "rawvideo", "-video_size", f"{width}x{height}", "-pixel_format", pixel,
              "-framerate", "25", "-i", "pipe:0", "-threads", "1", "-c:v", codec, *opts, "-f", codec, "pipe:1"]
    encoded = [subprocess.check_output([binary, *encode], input=src) for binary in (stock, candidate)]
    if not encoded[0] or encoded[0] != encoded[1]:
        raise ValueError(f"{codec} encoders emitted different packets")
    file = work / codec
    file.write_bytes(encoded[0])
    for source in (file, "pipe:0"):
        args = [*common, "-f", demux, "-i", source, "-fps_mode", "passthrough",
                "-threads", "1", "-pix_fmt", pixel, "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
        decoded = [subprocess.check_output([binary, *args], input=encoded[0] if source == "pipe:0" else None)
                   for binary in (stock, candidate)]
        if len(decoded[0]) != len(src) or decoded[0] != decoded[1]:
            raise ValueError(f"{codec} {source} decoded planes differed, or did not contain all {frames} frames")
    print(f"{codec}: {len(encoded[0])} encoded bytes, {frames * 2} file/pipe frames matched")


def check(stock, candidate):
    with TemporaryDirectory(prefix="ffmpeg-pixblock-") as temporary, ThreadPoolExecutor() as pool:
        work = Path(temporary)
        runs = [pool.submit(probe, build, work / name) for name, build in (("stock", stock), ("vive", candidate))]
        public = [pool.submit(media, stock / "ffmpeg", candidate / "ffmpeg", work, codec)
                  for codec in ("mpeg2video", "dnxhd")]
        a, b = (run.result() for run in runs)
        width = 96 * 2
        if a != b:
            offset = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            record, byte = divmod(offset, width)
            raise ValueError(f"callback record {record}, byte {byte} differed")
        if len(a) != 2 * 12 * 4 * 5 * 8 * width:
            raise ValueError(f"incomplete direct callback trace: {len(a)} bytes")
        print(f"{len(a) // width} callback records matched over {len(a)} coefficient and padding bytes")
        for job in public:
            job.result()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve())
