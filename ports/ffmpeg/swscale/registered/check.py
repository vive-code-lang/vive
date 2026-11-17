"""Compare complete output planes of separately linked FFmpeg 8.1.1 libraries."""
import argparse
from contextlib import ExitStack
import itertools
import json
from pathlib import Path
import shlex
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def replacement_object(build, unit, destination, source=None, flags=()):
    """Compile a single FFmpeg object with its own configured definitions."""
    recipe = subprocess.check_output(["make", "-nW", f"src/{unit}.c", "V=1", unit + ".o"],
                                     cwd=build, text=True)
    cmd, = [shlex.split(line) for line in recipe.splitlines() if " -c " in line and unit + ".c" in line]
    for option, path in (("-MF", destination.with_suffix(".d")), ("-MT", destination), ("-o", destination)):
        cmd[cmd.index(option) + 1] = str(path)
    include = (build / "src" / unit).resolve().parent
    if source is not None:
        cmd[-1] = str(source)
    cmd[1:1] = ["-I", str(include), *flags]
    subprocess.run(cmd, cwd=build, check=True)
    return destination


def probe(build, target, cc, link, source=HERE / "probe.c", *, cflags=(), objects=()):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    command = [cc, "-std=c11", "-O2", *cflags, "-I", build, "-I", (build / "src").resolve(),
               source, *objects, build / "libswscale/libswscale.a", build / "libavutil/libavutil.a"]
    if link:
        command += ["-L", link]
    for lib in ("swscale", "avutil"):
        command += shlex.split(config["EXTRALIBS-" + lib])
    subprocess.run([*command, "-o", target], check=True)


def cases():
    planar_rgb = ["gbrp", "gbrap"]
    packed_rgb = ["rgb24", "bgr24", "rgba", "argb", "bgra", "abgr"]
    pairs = list(itertools.product(planar_rgb, packed_rgb)) + list(itertools.product(packed_rgb, planar_rgb))
    for sub, uv, vu in (("420", "nv12", "nv21"), ("444", "nv24", "nv42")):
        yuv, yuva = "yuv" + sub + "p", "yuva" + sub + "p"
        pairs.extend(itertools.product((yuv, yuva), (uv, vu)))
        pairs.extend(itertools.product((uv, vu), (yuv,)))
    # Equal positive pitches exercise FFmpeg's bulk plane-copy padding.
    pairs.extend((fmt, fmt) for fmt in ("gray", "yuv420p", "gbrp", "rgba"))
    for sf, df in pairs:
        for w, h, pad in ((1, 1, 0), (5, 3, 7), (17, 8, 17), (34, 17, 32)):
            for si, di in ((0, 0), (15, 0), (0, 15), (5, 10), (15, 15)):
                for split, bottom in ((0, 0), (2, 0), (2, 1)) if h > 2 else ((0, 0),):
                    yield sf, df, w, h, si, di, pad, split, bottom, w, h, 16
    scales = (("gray", "gray"), ("gray", "gray16le"), ("gray16be", "gray"),
              ("gray16le", "gray16be"), ("grayf32le", "gray"), ("gbrp", "yuv420p"),
              ("rgb24", "yuv444p16le"), ("yuv420p10be", "yuv422p"),
              ("yuv420p", "yuv444p"), ("gbrp16be", "gbrp16le"),
              ("yuv420p", "yuv420p9be"), ("yuv444p10le", "yuv444p10be"),
              ("yuv444p16le", "yuv422p12le"), ("yuv422p", "yuv444p14be"))
    for sf, df in scales:
        for w, h, dw, dh in ((7, 3, 15, 7), (35, 18, 9, 14), (16, 9, 25, 13)):
            for si, di, split in ((0, 0, 0), (15, 0, 2), (0, 15, 0), (5, 10, 2)):
                for flags in (2, 4, 16, 512):  # bilinear, bicubic, point, Lanczos
                    yield sf, df, w, h, si, di, 32, split, 0, dw, dh, flags


def vertical_chroma_step(fmt):
    if "410" in fmt:
        return 4
    if "420" in fmt or "440" in fmt or fmt in ("nv12", "nv21", "p010le", "p010be", "p016le", "p016be"):
        return 2
    return 1


def bottom_chroma_case(spec):
    sf, df, w, h, _, _, _, split, bottom, dw, dh = spec[:11]
    return (bottom and split and w == dw and h == dh
            and (h % vertical_chroma_step(sf) or h % vertical_chroma_step(df)))


def run(stock, vive, frame_cases=cases, *, corrected_slices=False, tight=False, visible=False, backed=False,
        cpus=("0", "1"), runner=(), byteorder="="):
    frames = refused = 0
    for cpu in cpus:
        expected = subprocess.check_output([*runner, stock, cpu, "palette"])
        actual = subprocess.check_output([*runner, vive, cpu, "palette"])
        if expected != actual:
            raise ValueError(f"public palette conversion differs with CPU dispatch {cpu}")
        with ExitStack() as stack:
            options = [name for name, enabled in (("tight", tight), ("visible", visible), ("backed", backed)) if enabled]
            pair = [stack.enter_context(subprocess.Popen([*runner, exe, cpu, *options], stdin=subprocess.PIPE, stdout=subprocess.PIPE))
                    for exe in (stock, vive)]
            try:
                for spec in frame_cases():
                    data = []
                    reverse_control = corrected_slices and bottom_chroma_case(spec)
                    for index, proc in enumerate(pair):
                        # Stock's reverse chroma can read and write a row outside
                        # the image. Its forward delivery of the same source slices
                        # supplies the visible bytes and preserves destination guards.
                        entry = (*spec[:8], 0, *spec[9:]) if index == 0 and reverse_control else spec
                        proc.stdin.write((" ".join(map(str, entry)) + "\n").encode())
                        proc.stdin.flush()
                        prefix = proc.stdout.read(8)
                        if len(prefix) != 8:
                            raise RuntimeError(f"{proc.args} exited {proc.poll()} for {spec}")
                        size, = struct.unpack(byteorder + "Q", prefix)
                        image = proc.stdout.read(size)
                        if index == 0 and reverse_control and image:
                            h, split = spec[3], spec[7]
                            slices = (h - split - 1) // -split if split < 0 else 2
                            counts = struct.unpack_from(f"{byteorder}{slices}i", image)
                            image = struct.pack(f"{byteorder}{slices}i", *reversed(counts)) + image[4 * slices:]
                        data.append(image)
                    if len(data[0]) != len(data[1]):
                        raise ValueError(f"{spec}, CPU dispatch {cpu}, result sizes {len(data[0])} and {len(data[1])}")
                    if data[0] != data[1]:
                        off = next(i for i, pair_bytes in enumerate(zip(*data)) if pair_bytes[0] != pair_bytes[1])
                        raise ValueError(f"{spec}, CPU dispatch {cpu}, byte {off}: stock {data[0][off]}, Vive {data[1][off]}")
                    if data[0]:
                        frames += 1
                    else:
                        refused += 1
            finally:
                for proc in pair:
                    proc.stdin.close()
            for proc in pair:
                if proc.wait():
                    raise RuntimeError(f"{proc.args} exited {proc.returncode}")
    return {"frames": frames, "refused_contexts": refused,
            "cpu_dispatch": [{"0": "scalar", "1": "native"}.get(cpu, cpu) for cpu in cpus], "palette": ["packed24", "packed32"],
            "compared": "sws_scale return values and visible pixels" if visible else
                        "sws_scale return values, entire destination allocations and canaries"}


def main(description, frame_cases, *, corrected_slices=False, backed=False, component_aliases=False):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--link", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-sws-") as tmp:
        exes = [Path(tmp) / name for name in ("stock", "vive")]
        probe(args.stock.resolve(), exes[0], args.cc, None)
        probe(args.vive.resolve(), exes[1], args.cc, args.link.resolve())
        result = run(*exes, frame_cases, corrected_slices=corrected_slices, backed=backed)
        if component_aliases:
            result["raw_visible_frames"] = run(*exes, frame_cases, corrected_slices=corrected_slices, visible=True)["frames"]
            for exe, build, link in zip(exes, (args.stock.resolve(), args.vive.resolve()), (None, args.link.resolve())):
                probe(build, exe, args.cc, link, source=HERE / "alias_probe.c")
            count = 0
            for cpu in ("0", "1"):
                ref, new = (subprocess.check_output([exe, cpu]) for exe in exes)
                if ref != new:
                    off = next(i for i, (a, b) in enumerate(zip(ref, new)) if a != b)
                    raise ValueError(f"component aliases differ, CPU {cpu}, case {off // 16388}, byte {off % 16388}")
                count += len(new) // 16388
            result["component_alias_frames"] = count
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main(__doc__, cases, corrected_slices=True, backed=True, component_aliases=True)
