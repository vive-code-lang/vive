"""Compare the registered HEVC decoder’s real and damaged slice headers with stock."""
import argparse
import shlex
import shutil
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from upstream.native_probe import compile_unit, relink
from h26x.hevc_slice_header.build import ROOTS, library


def conformance(stock, out, obj, archive, samples):
    relink(stock, obj, out / "ffprobe", (archive,), program="ffprobe")
    sample_var = "SAMPLES=" + str(samples.resolve())
    listing = subprocess.check_output(["make", "fate-list", sample_var], cwd=stock, text=True)
    targets = [name for name in listing.split() if name.startswith("fate-hevc-")]
    recipes = subprocess.check_output(["make", "-n", *targets, sample_var], cwd=stock, text=True)
    commands = [shlex.split(line) for line in recipes.splitlines() if "fate-run.sh fate-hevc-" in line]
    assert {c[1] for c in commands} == set(targets)
    lane = out / "fate"
    reports = lane / "tests/data/fate"
    reports.mkdir(parents=True, exist_ok=True)
    for command in commands:
        command[4] = str(out)
        subprocess.run(command, cwd=lane, check=True)
        name = command[1].removeprefix("fate-")
        assert (reports / (name + ".rep")).read_text().split(":")[:2] == [name, "0"]
    print(f"{len(commands)} upstream HEVC references passed", flush=True)


def snapshots(probes, stream):
    a, b = (subprocess.run([probe, stream], capture_output=True, check=True) for probe in probes)
    state_size, = struct.unpack_from("=I", a.stdout)
    at = 4
    record = 0
    while at < len(a.stdout):
        fields = struct.unpack_from("=8i", a.stdout, at)
        size = 32 + state_size + (fields[7] * 4 if fields[4] else 0)
        expected, actual = a.stdout[at:at + size], b.stdout[at:at + size]
        if expected != actual:
            index = next(i for i, (x, y) in enumerate(zip(expected, actual)) if x != y)
            raise AssertionError((stream.name, record, fields, struct.unpack_from("=8i", actual), index))
        at += size
        record += 1
    assert at == len(a.stdout) == len(b.stdout)
    assert a.stderr == b.stderr, f"{stream.name}: slice diagnostics differ"
    print(f"{stream.name}: {a.stderr.splitlines()[-1].decode()}", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--native", type=Path, default=PORT.parents[1] / "core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default="cc")
    p.add_argument("--fate-samples", type=Path)
    p.add_argument("streams", type=Path, nargs="+")
    args = p.parse_args()
    stock, out = args.stock.resolve(), args.out.resolve()
    source = (stock / "src").resolve()
    rel = Path("libavcodec/hevc/hevcdec.c")
    changed = out / "source" / rel
    changed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source / rel, changed)
    subprocess.run(["git", "apply", "--include=" + str(rel), HERE / "ffmpeg.patch"], cwd=out / "source", check=True)
    link = out / "link"
    archive = library(link, args.native.resolve(), args.cc, PORT.parents[1] / "core/runtime")
    flags = ["-DCONFIG_LIBVIVE_HEVC_SLICE_HEADER=1", "-I", link]
    obj = out / "hevcdec.o"
    compile_unit(stock, rel, changed, obj, flags)
    imports = subprocess.check_output(["nm", "-u", obj], text=True)
    assert all("vive_" + name in imports for name in ROOTS)
    exe = out / "ffmpeg"
    relink(stock, obj, exe, (archive,))
    probes = []
    for label, path, options, libs in (("stock", source / rel, [], ()), ("checked", changed, flags, (archive,))):
        probe = out / (label + "-header")
        obj = probe.with_suffix(".o")
        compile_unit(stock, rel, HERE / "probe.c", obj, [*options, f'-DVIVE_TEST_HEVC_DEC="{path}"'])
        relink(stock, obj, probe, libs, probe=True)
        probes.append(probe)
    for stream in args.streams:
        snapshots(probes, stream)
        cmd = ["-v", "error", "-threads", "1", "-f", "hevc", "-i", stream, "-f", "framemd5", "-"]
        a, b = (subprocess.check_output([program, *cmd]) for program in (stock / "ffmpeg", exe))
        count = sum(row.startswith(b"0,") for row in a.splitlines())
        assert count and a == b, stream
        print(f"{stream.name}: {count} decoded frame records matched", flush=True)
    if args.fate_samples:
        conformance(stock, out, out / "hevcdec.o", archive, args.fate_samples)


if __name__ == "__main__":
    main()
