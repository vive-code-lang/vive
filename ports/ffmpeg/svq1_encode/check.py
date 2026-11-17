"""Check Sorenson vector decisions independently and compare public encoded packets."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.native_probe import relink


def vectors(stock, link, work, cc):
    src = (stock / "src").resolve()
    unit = (src / "libavcodec/svq1enc.c").read_text()
    prefix = unit[:unit.index("static void svq1_write_header")]
    block = unit[unit.index("static int encode_block("):unit.index("static void init_block_index")]
    (work / "stock_vq.h").write_text(prefix + block.replace("encode_block(", "original_block("))
    obj, exe = work / "vq.o", work / "vq"
    subprocess.run([cc, "-O2", "-I", stock, "-I", src, "-I", src / "libavcodec", "-I", work,
                    "-I", link, "-c", HERE / "check.c", "-o", obj], check=True)
    relink(stock, obj, exe, archives=[link / "libvive_svq1_encode.a"], probe=True)
    subprocess.run([exe], check=True)


def api_comparisons(stock, checked, work, cc):
    exes = []
    for name, build in (("stock", stock), ("checked", checked)):
        obj, exe = work / (name + ".o"), work / (name + "-api")
        subprocess.run([cc, "-O2", "-I", build, "-I", build / "src", "-c", HERE / "encoder_api.c", "-o", obj], check=True)
        relink(build, obj, exe, probe=True)
        exes.append(exe)
    params = [(w, h, g, e, m, 0, f) for w, h in ((16, 16), (53, 37))
              for g in (0, 1, 3, -2) for e in (0, 1) for m, f in (("zero", 0), ("epzs", 1), ("xone", 0))]
    params += [(64, 47, 3, 1, "epzs", 1, 0), (4096, 16, 1, 1, "zero", 0, 0), (16, 4096, 1, 0, "epzs", 0, 0)]
    def compare(args):
        traces = [subprocess.check_output([exe, *map(str, args)]) for exe in exes]
        if traces[0] != traces[1]:
            raise ValueError(f"Encoder API changed for {args}")
        if args[5] and b"-12" not in traces[0]:
            raise ValueError("The packet allocator did not exercise ENOMEM")
    with ThreadPoolExecutor() as pool:
        list(pool.map(compare, params))
    print(f"{len(params)} public API, allocation, packet metadata, and signed-stride cases matched")


def pixels(width, height, pattern):
    out = bytearray()
    for frame in range(5):
        for plane in range(3):
            w, h = (width, height) if not plane else ((width + 3) // 4, (height + 3) // 4)
            for y in range(h):
                for x in range(w):
                    if pattern == 0:
                        value = x + 2*y + 7*frame + plane*59
                    elif pattern == 1:
                        value = 15 + 210*((x//5 + y//7 + frame//2 + plane) & 1)
                    elif pattern == 2:
                        value = ((x*971 + y*173 + frame*2731 + plane*2137) ^ ((x*y + frame) << 3)) >> 2
                    else:
                        value = 90 + plane*21
                    out.append(value & 255)
    return out


def check(stock, checked, cc):
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        vectors(stock, checked.parent / "link", work, cc)
        api_comparisons(stock, checked, work, cc)
        shapes = [(16, 16, 0), (53, 37, 1), (80, 64, 2), (128, 96, 3), (160, 120, 0)]
        for width, height, pattern in shapes:
            (work / f"{width}.raw").write_bytes(pixels(width, height, pattern))

        def packet(case):
            width, height, method, quality, gop = case
            args = ["-v", "error", "-f", "rawvideo", "-pixel_format", "yuv410p", "-video_size",
                    f"{width}x{height}", "-framerate", "25", "-i", work / f"{width}.raw", "-an",
                    "-threads", "1", "-fflags", "+bitexact", "-flags", "+bitexact", "-motion-est",
                    method, "-q:v", str(quality), "-g", str(gop), "-c:v", "svq1", "-f", "nut", "-"]
            streams = [subprocess.check_output([build / "ffmpeg", *args]) for build in (stock, checked)]
            if streams[0] != streams[1]:
                raise ValueError(f"Encoded packets differ for {case}")
            decode = ["-v", "error", "-i", "pipe:0", "-an", "-c:v", "rawvideo", "-f", "framemd5", "-"]
            outputs = [subprocess.check_output([build / "ffmpeg", *decode], input=data)
                       for build, data in zip((stock, checked), reversed(streams))]
            if outputs[0] != outputs[1] or sum(line[:1].isdigit() for line in outputs[0].splitlines()) != 5:
                raise ValueError(f"Cross-decoded frame bytes or timestamps differ for {case}")

        cases = [(w, h, m, q, g) for w, h, _ in shapes for m in ("zero", "epzs", "xone")
                 for q, g in ((2, 1), (10, 3), (23, 0))]
        with ThreadPoolExecutor() as pool:
            list(pool.map(packet, cases))
    print(f"{len(cases)} stock/checked encodes and cross-decodes matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("checked", type=Path)
    p.add_argument("--cc", default="cc")
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.cc)
