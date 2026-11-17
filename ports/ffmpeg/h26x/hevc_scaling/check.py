"""Compare private HEVC SPS/PPS helpers and a relinked software decoder with stock FFmpeg."""
import argparse
import random
import shlex
import shutil
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from avutil.backptr.build import recipe
from h26x.hevc_scaling.build import ROOTS, library


def compile_unit(stock, source, unit, output, flags=()):
    command = recipe(stock, (stock / "src").resolve() / "libavcodec/hevc/ps.c",
                     "libavcodec/hevc/ps.o")
    for i, arg in enumerate(command):
        if arg.endswith("/hevc/ps.c"):
            command[i] = unit
        elif arg.endswith("/hevc/ps.o"):
            command[i] = output
        elif arg.endswith("/hevc/ps.d"):
            command[i] = output.with_suffix(".d")
    command[1:1] = [*flags, "-I", source / "libavcodec/hevc", "-I", source / "libavcodec"]
    subprocess.run(command, cwd=stock, check=True)


def relink(stock, obj, exe, archive=(), probe=False):
    command = recipe(stock, "libavcodec/libavcodec.a", "ffmpeg_g")
    if probe:
        command = [arg for arg in command if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    command[command.index("-o") + 1] = exe
    command[1:1] = [obj]
    subprocess.run([*command, *archive], cwd=stock, check=True)


def ue(value):
    digits = f"{value + 1:b}"
    return "0" * (len(digits) - 1) + digits


def se(value):
    return ue(-2 * value if value <= 0 else 2 * value - 1)


def matrices(variant, invalid=None):
    rng = random.Random(variant)
    source = ""
    for level in range(4):
        step = 3 if level == 3 else 1
        for matrix in range(0, 6, step):
            if invalid == (level, matrix, "distance"):
                return source + "0" + ue(matrix // step + 1)
            if invalid and invalid[:2] == (level, matrix):
                return source + "1" + se(invalid[2])
            if variant == 0 or (variant % 3 == 0 and matrix) or (level + matrix + variant) % 4 == 0:
                distance = 0 if variant == 0 else rng.randrange(matrix // step + 1)
                source += "0" + ue(distance)
            else:
                source += "1"
                if level >= 2:
                    source += se(rng.choice([-7, 0, 247]))
                source += "".join(se(rng.randrange(-128, 128)) for _ in range(16 if level == 0 else 64))
    return source


def cases():
    yield "defaults", (1, 0, 0, 0, 0), ""
    for depth in (0, 7, 8, 9, 10, 11, 12, 13, 16):
        for chroma in (0, 1, 2, 3, 4, 255):
            for fmt in (0, 0xffffffff):
                yield f"format {depth}/{chroma}/{fmt}", (3, depth, chroma, fmt, 0), ""
    for variant in range(12):
        for chroma in range(4):
            offset = (variant + chroma) % 8
            yield f"matrix {variant}/{chroma}", (2, 0, chroma, 0, offset), "0" * offset + matrices(variant)
    source = matrices(5)
    for count in (0, 1, 7, 13, 31, 89, len(source) // 2, len(source) - 1):
        yield f"truncated at bit {count}", (2, 0, 3, 0, 0), source[:count]
    for level in range(4):
        step = 3 if level == 3 else 1
        for matrix in range(0, 6, step):
            for bad in (("distance", -8, 248) if level >= 2 else ("distance",)):
                yield f"reject {level}/{matrix}/{bad}", (2, 0, 3, 0, 0), matrices(5, (level, matrix, bad))


def compare_private(stock, checked):
    payload = bytearray()
    rows = list(cases())
    for _, header, bits in rows:
        count = (len(bits) + 7) // 8
        payload.extend(struct.pack("=6I", *header, len(bits)))
        if count:
            payload.extend(int(bits.ljust(count * 8, "0"), 2).to_bytes(count, "big"))
    results = [subprocess.run([exe], input=payload, capture_output=True, check=True) for exe in (stock, checked)]
    assert results[0].stderr == results[1].stderr, "scaling-list diagnostics differ"
    start = 0
    for name, header, _ in rows:
        stop = start + 40 + (0 if header[0] == 3 else 4 * 6 * 64 + 2 * 6)
        reference, actual = (r.stdout[start:stop] for r in results)
        assert len(reference) == stop - start and reference == actual, name
        status = struct.unpack_from("=i", actual)[0]
        if name.startswith("reject"):
            assert status < 0, name
        elif name == "defaults" or name.startswith("matrix"):
            assert status == 0, name
        start = stop
    assert all(len(r.stdout) == start for r in results)
    return len(rows)


def conformance(stock, checked, samples):
    names = ("SLIST_A_Sony_4", "SLIST_B_Sony_8", "SLIST_C_Sony_3", "SLIST_D_Sony_9",
             "QMATRIX_A_RExt_Sony_1")
    targets = ["fate-hevc-conformance-" + name for name in names]
    recipes = subprocess.check_output(["make", "-n", *targets, f"SAMPLES={samples.resolve()}"],
                                      cwd=stock, text=True)
    commands = [shlex.split(line) for line in recipes.splitlines() if "fate-run.sh fate-" in line]
    assert {command[1] for command in commands} == set(targets)
    for label, binaries in (("stock", stock), ("checked", checked.parent)):
        lane = checked.parent / ("fate-" + label)
        reports = lane / "tests/data/fate"
        reports.mkdir(parents=True, exist_ok=True)
        for command in commands:
            command[4] = str(binaries)
            subprocess.run(command, cwd=lane, check=True)
            name = command[1].removeprefix("fate-")
            receipt = (reports / (name + ".rep")).read_text().split(":")
            assert receipt[:2] == [name, "0"], receipt
        print(f"{label}: {len(commands)} upstream HEVC scaling-list FATE references matched")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", type=Path, required=True, help="Configured and built pinned FFmpeg tree")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--native", type=Path, default=PORT.parents[1] / "core/.lake/build/bin/nativeC")
    cli.add_argument("--cc", default="cc")
    cli.add_argument("--fate-samples", type=Path, help="Upstream FATE sample directory")
    cli.add_argument("streams", nargs="*", type=Path)
    args = cli.parse_args()
    stock, out = args.stock.resolve(), args.out.resolve()
    source = (stock / "src").resolve()
    overlay = out / "source"
    relative = Path("libavcodec/hevc/ps.c")
    changed = overlay / relative
    changed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source / relative, changed)
    subprocess.run(["git", "apply", "--include=" + str(relative), HERE / "ffmpeg.patch"], cwd=overlay, check=True)
    link = out / "link"
    archive = library(link, args.native.resolve(), args.cc, PORT.parents[1] / "core/runtime")
    flags = ["-DCONFIG_LIBVIVE_HEVC_SCALING=1", "-I", link]
    obj = out / "ps.o"
    compile_unit(stock, source, changed, obj, flags)
    imports = subprocess.check_output(["nm", "-u", obj], text=True)
    assert all("vive_" + name in imports for name in ROOTS)
    executable = out / "ffmpeg"
    relink(stock, obj, executable, (archive,))
    probes = []
    for name, path, options, libs in (("stock", source / relative, [], ()),
                                      ("checked", changed, flags, (archive,))):
        probe = out / (name + "-probe")
        obj = probe.with_suffix(".o")
        compile_unit(stock, source, HERE / "probe.c", obj, [*options, f'-DVIVE_TEST_HEVC_PS="{path}"'])
        relink(stock, obj, probe, libs, probe=True)
        probes.append(probe)
    print(f"{compare_private(*probes)} private helper cases matched")
    if args.fate_samples:
        conformance(stock, executable, args.fate_samples)
    for stream in args.streams:
        command = ["-v", "error", "-threads", "1", "-f", "hevc", "-i", stream.resolve(),
                   "-map", "0:v:0", "-f", "framemd5", "-"]
        old, new = (subprocess.check_output([exe, *command]) for exe in (stock / "ffmpeg", executable))
        frames = sum(line.startswith(b"0,") for line in old.splitlines())
        assert frames and new == old, stream
        print(f"{stream.name}: {frames} decoded frames matched")


if __name__ == "__main__":
    main()
