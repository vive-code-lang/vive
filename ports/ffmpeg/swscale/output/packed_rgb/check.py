"""Compare stock packed RGB callbacks, error diffusion state, and public scaled frames."""
import argparse
import json
from pathlib import Path
from shutil import copyfile
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from swscale.registered.check import probe, replacement_object


def compare_rows(exes, *args):
    expected, actual = (subprocess.check_output([exe, *args]) for exe in exes)
    record = struct.Struct("=9I")
    at = count = 0
    while at < len(expected):
        key = record.unpack_from(expected, at)
        if record.unpack_from(actual, at) != key:
            raise ValueError(f"callback selection differs at {key}")
        at += record.size
        size = key[-1]
        a, b = expected[at:at + size], actual[at:at + size]
        if a != b:
            i = next(i for i, pair in enumerate(zip(a, b, strict=True)) if pair[0] != pair[1])
            raise ValueError(f"format/full/alpha/width/dither/mode/trial/y {key[:-1]}, "
                             f"byte {i}: stock {a[i]}, Vive {b[i]}")
        at += size
        count += 1
    if at != len(actual):
        raise ValueError("additional callback output")
    return count


def compare_frames(exes, formats):
    cases = [(src, dst, 37, 16, 5, 10, 64, split, 0, width, 13, flags)
             for dst in formats for src in ("yuv420p", "yuva444p")
             for width, split, flags in ((31, 0, 4), (46, 8, 2 | 0x2000))]
    for dst in ("bgra", "rgba", "bgr24", "rgb555le", "rgb565le"):
        for src in ("yuv420p", "yuva420p", "yuva444p"):
            for width, height, flags in ((30, 16, 2), (42, 27, 2), (36, 11, 512),
                                         (34, 14, 4 | 0x40000), (39, 24, 2 | 0x40000)):
                cases.append((src, dst, 37, 16, 5, 10, 64, 0, 0, width, height, flags))
    request = "".join(" ".join(map(str, case)) + "\n" for case in cases).encode()
    for cpu in ("0", "1"):
        expected, actual = (subprocess.check_output([exe, cpu, "backed"], input=request) for exe in exes)
        at = 0
        for case in cases:
            n, = struct.unpack_from("=Q", expected, at)
            m, = struct.unpack_from("=Q", actual, at)
            at += 8
            if not n or n != m:
                raise ValueError(f"public frame sizes {n}, {m} on {case}")
            rows = struct.unpack_from("=ii" if case[7] else "=i", expected, at)
            if any(r < 0 for r in rows) or sum(rows) != case[10]:
                raise ValueError(f"stock returned {rows} on {case}")
            a, b = expected[at:at + n], actual[at:at + n]
            if a != b:
                i = next(i for i, pair in enumerate(zip(a, b, strict=True)) if pair[0] != pair[1])
                raise ValueError(f"public CPU {cpu} {case}, byte {i}: stock {a[i]}, Vive {b[i]}")
            at += n
        if at != len(expected) or at != len(actual):
            raise ValueError("additional frame output")
    return len(cases) * 2


def loong_reference(stock, work):
    config = set((stock / "config.h").read_text().splitlines())
    units = [f"libswscale/loongarch/output_{isa}" for isa in ("lsx", "lasx")
             if f"#define HAVE_{isa.upper()} 1" in config]
    if not units:
        return ()
    # Pristine 8.1.1 loads V pixels from the array of pointers and combines
    # the wrong two chroma rows; the LSX alpha path also reads an uninitialized
    # value. Recompile only the stock objects whose oracle needs the repair.
    source = work / "reference"
    for unit in units:
        dest = source / (unit + ".c")
        dest.parent.mkdir(parents=True, exist_ok=True)
        copyfile(stock / "src" / (unit + ".c"), dest)
    patch = HERE / "loong-reference.patch"
    subprocess.run(["git", "apply", *["--include=" + unit + ".c" for unit in units], patch], cwd=source, check=True)
    return tuple(replacement_object(stock, unit, work / (Path(unit).name + ".o"), source / (unit + ".c"))
                 for unit in units)


def check(stock, vive, link, cc, work, objects=()):
    private, public = [], []
    reference = loong_reference(stock, work)
    for name, build, libs, objs in (("stock", stock, None, reference), ("vive", vive, link, objects)):
        p, c = work / (name + "-rows"), work / (name + "-frames")
        probe(build, p, cc, libs, source=HERE / "probe.c", objects=objs)
        probe(build, c, cc, libs, objects=objs)
        private.append(p)
        public.append(c)
    names = [subprocess.check_output([p, "--formats"], text=True).splitlines() for p in private]
    if names[0] != names[1]:
        raise ValueError("public output registrations differ")
    result = {"callback_rows": compare_rows(private), "native_filter_rows": compare_rows(private, "--filtered"),
            "public_frames": compare_frames(public, names[0]),
            "output_formats": len(names[0]), "cpu": ["scalar", "native"]}
    if reference:
        result.update(lsx_filter_rows=compare_rows(private, "--lsx"), reference="FFmpeg 8.1.1 with loong-reference.patch")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-packed-rgb-") as directory:
        print(json.dumps(check(args.stock.resolve(), args.vive.resolve(), args.link.resolve(),
                               args.cc, Path(directory)), indent=2))
