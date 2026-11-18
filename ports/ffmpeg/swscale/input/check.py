"""Compare input callback working samples and public scaled frames with FFmpeg 8.1.1."""
import argparse
import json
from pathlib import Path
import shlex
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe


def records(output):
    at = 0
    while at < len(output):
        fmt, half, op, seed, w, n = struct.unpack_from("=6I", output, at)
        at += 24
        size = 2 * w * n
        yield (fmt, half, op, seed, w, n), output[at:at + size]
        at += size


def public_cases(inputs):
    for sf in inputs:
        for df in ("yuv420p", "yuva444p", "gbrp16le"):
            for w, h, dw, dh, si, di, split, flags in (
                (35, 12, 19, 7, 0, 0, 0, 4), (17, 8, 26, 13, 5, 10, 4, 4),
                (64, 16, 47, 19, 15, 0, 0, 2 | 0x4000),  # full-width input chroma
            ):
                yield sf, df, w, h, si, di, 64, split, 0, dw, dh, flags


def compare_frames(expected, actual, cases, cpu):
    at = 0
    for case in cases:
        sizes = [struct.unpack_from("=Q", result, at)[0] for result in (expected, actual)]
        at += 8
        rows = struct.unpack_from("=ii" if case[7] else "=i", expected, at)
        if min(rows) < 0 or sum(rows) != case[10]:
            raise ValueError(f"stock sws_scale returned {rows} for {case}")
        if sizes[0] != sizes[1]:
            raise ValueError(f"output sizes {sizes} for {case}, CPU policy {cpu}")
        a, b = expected[at:at + sizes[0]], actual[at:at + sizes[1]]
        if a != b:
            where = next(i for i, (x, y) in enumerate(zip(a, b)) if x != y)
            raise ValueError(f"{case} CPU {cpu}, byte {where}: stock {a[where]}, Vive {b[where]}")
        at += sizes[0]
    if any(at != len(result) for result in (expected, actual)):
        raise ValueError("unexpected extra frame data")


def float_depth_control(stock, tmp, cc, probe_source=None):
    """Replace one stock C object, keeping its native input and scaling implementations."""
    work = tmp / "float-depth"
    source = (stock / "src/libswscale/utils.c").resolve()
    patched = work / "libswscale/utils.c"
    patched.parent.mkdir(parents=True)
    shutil.copyfile(source, patched)
    subprocess.run(["git", "apply", HERE / "float-depth.patch"], cwd=work, check=True)
    recipe = subprocess.check_output(
        ["make", "-sn", "-W", "src/libswscale/utils.c", "V=1", "libswscale/utils.o"],
        cwd=stock, text=True)
    cmd, = [shlex.split(line) for line in recipe.splitlines() if " -c " in line and "libswscale/utils.c" in line]
    obj = work / "utils.o"
    paths = {"src/libswscale/utils.c": patched, str(source): patched, "libswscale/utils.o": obj,
             "libswscale/utils.d": work / "utils.d"}
    cmd = [paths.get(arg, arg) for arg in cmd]
    at = cmd.index("-c")
    cmd[at:at] = ["-iquote", source.parent]
    subprocess.run(cmd, cwd=stock, check=True)
    target = work / "public"
    options = {"source": probe_source} if probe_source is not None else {}
    probe(stock, target, cc, None, objects=(obj,), **options)
    return target


def check(stock, vive, link, cc, tmp, float_stock=None):
    out = {}
    direct, public, workers = [], [], []
    for build, name, lib in ((stock, "stock", None), (vive, "vive", link)):
        inp = tmp / (name + "-input")
        probe(build, inp, cc, lib, source=HERE / "probe.c")
        direct.append(subprocess.check_output([inp]))
        workers.append(inp)
        pub = tmp / (name + "-public")
        probe(build, pub, cc, lib)
        public.append(pub)
    formats = set()
    count = float_samples = 0
    for a, b in zip(records(direct[0]), records(direct[1]), strict=True):
        if a[0] != b[0]:
            raise ValueError(f"callback registrations differ: {a[0]} vs {b[0]}")
        if a[1] != b[1]:
            offset = next(i for i, (x, y) in enumerate(zip(a[1], b[1])) if x != y)
            raise ValueError(f"callback {a[0]}, byte {offset}: stock {a[1][offset]}, Vive {b[1][offset]}")
        if a[0][3] >= 4:
            float_samples += a[0][4]
        else:
            formats.add(a[0][0])
            count += 1
    out.update(callback_rows=count, formats_with_callbacks=len(formats), float_boundary_samples=float_samples)
    names = [subprocess.check_output([path, "--formats"], text=True).splitlines() for path in workers]
    if names[0] != names[1]:
        raise ValueError("registered input formats differ")
    repaired = None
    if float_stock:
        repaired = tmp / "stock-float-depth"
        probe(float_stock, repaired, cc, None)
    frames, exceptions = 0, []
    for cpu in ("0", "1"):
        palettes = [subprocess.check_output([path, "--palette", cpu]) for path in workers]
        if palettes[0] != palettes[1]:
            raise ValueError(f"paletted public conversion differs with CPU policy {cpu}")
        frames += 1
        yaf = ("yaf32le", "yaf32be")
        others = [name for name in names[0] if name != "pal8" and name not in yaf]
        for formats in (others, *([name] for name in yaf if name in names[0])):
            cases = list(public_cases(formats))
            request = "".join(" ".join(map(str, case)) + "\n" for case in cases).encode()
            ref = subprocess.run([public[0], cpu, "backed"], cwd=tmp, input=request, capture_output=True)
            if ref.returncode:
                error = ref.stderr.decode(errors="replace").splitlines()
                if not (cpu == "1" and formats[0] in yaf and any("Assertion c->srcBpc == 16" in s for s in error)):
                    raise RuntimeError(f"stock returned {ref.returncode} for {formats}, {error}")
                # FFmpeg 8.1.1's x86 native initializer aborts before it
                # reads YAF32 samples. Keep the failure and name the oracle.
                if repaired is None:
                    repaired = float_depth_control(stock, tmp, cc)
                expected = subprocess.check_output([repaired, cpu, "backed"], input=request)
                exceptions.append({"input": formats[0], "exit": ref.returncode, "error": error[-1],
                                   "reference": "native with float-depth.patch"})
            else:
                expected = ref.stdout
            actual = subprocess.check_output([public[1], cpu, "backed"], input=request)
            compare_frames(expected, actual, cases, cpu)
            frames += len(cases)
    return dict(out, public_frames=frames, public_input_formats=len(names[0]), cpu=["scalar", "native"],
                stock_failures=exceptions)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--link", type=Path, required=True)
    parser.add_argument("--float-stock", type=Path,
                        help="stock build with only float-depth.patch for x86's YAF32 assertion")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-sws-input-") as tmp:
        print(json.dumps(check(args.stock.resolve(), args.vive.resolve(), args.link.resolve(),
                               args.cc, Path(tmp), args.float_stock.resolve() if args.float_stock else None), indent=2))
