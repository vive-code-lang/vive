"""Compare effective x86 dispatch, raw PS callback buffers and decoded HE-AACv2 output."""
import argparse
import io
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[5]))
from upstream.avcodec_client import compile_client
from aac.sbr.ps_reconstruction.dsp.x86.build import ROOTS


def records(exe, subset, ieee=False):
    proc = subprocess.run([exe, str(subset), str(int(ieee))], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if proc.returncode == 77:
        return None
    if proc.returncode:
        raise ValueError(f"{exe.name} CPU subset {subset}: {proc.returncode}, {proc.stderr.decode()}")
    stream = io.BytesIO(proc.stdout)
    result = {}
    while hdr := stream.readline():
        label, index, size = hdr.split()
        data = stream.read(int(size))
        if len(data) != int(size):
            raise ValueError("short PS callback output")
        result[(label.decode(), int(index))] = data
    return result


def compare(expected, actual, subset, *, selected_only=False):
    ((_, cpu), selected), = [(k, v) for k, v in expected.items() if k[0] == "dispatch"]
    slots = {"energy": 0, "gain": 1, "filter": 2, "interleave": 3, "deinterleave": 4}
    if actual is None or actual.keys() != expected.keys():
        raise ValueError(f"CPU subset {subset}: callback sequence differs")
    for key, before in expected.items():
        name, test = key
        if selected_only and name != "dispatch":
            slot = 6 + test % 2 if name in ("left", "right") else slots[name]
            if not selected[slot]:
                continue
        after = actual[key]
        if before != after:
            i = next(i for i, (a, b) in enumerate(zip(before, after)) if a != b)
            at = i - i % 4
            raise ValueError(f"CPU subset {subset}, {key}, word {at // 4}: "
                             f"{before[at:at+4].hex()} != {after[at:at+4].hex()}")
    return cpu, selected


def tuned_driver(checked, temp, exports, runtime, cc):
    objects = []
    for name in (*ROOTS, "aac_psdsp_scale_float"):
        obj = temp / (name + ".o")
        subprocess.run([cc, "-O2", "-march=native", "-fPIC", "-I", runtime,
                        "-c", exports / (name + ".c"), "-o", obj], check=True)
        objects.append(obj)
    return compile_client(checked, HERE / "probe.c", temp / "tuned", cc=cc, flags=objects)


def validate(stock, checked, samples, temp, exports=None, runtime=None, cc="clang"):
    archives = [subprocess.check_output(["ar", "t", product / "libavcodec/libavcodec.a"], text=True).splitlines()
                for product in (stock, checked)]
    if "aacpsdsp.o" not in archives[0] or "aacpsdsp.o" in archives[1]:
        raise ValueError("the native and checked archives did not select their respective PS workers")
    imported = subprocess.check_output(["nm", "-u", checked / "libavcodec/x86/aacpsdsp_init.o"], text=True)
    symbols = {line.split()[-1] for line in imported.splitlines() if line.split()}
    if not {"vive_aac_psdsp_x86_select", "vive_aac_psdsp_x86_filter"} <= symbols:
        raise ValueError(f"x86 decoder missing checked roots: {symbols}")
    if any(name.startswith("ff_ps_") for name in symbols):
        raise ValueError(f"x86 decoder still imports native assembler callbacks: {symbols}")
    drivers = [compile_client(build, HERE / "probe.c", temp / arm)
               for build, arm in ((stock, "stock"), (checked, "surface"))]

    tuned = tuned_driver(checked, temp, exports, runtime, cc) if exports else None
    masks, filters = {}, {}
    for subset in range(17):
        expected, actual = (records(exe, subset) for exe in drivers)
        if expected is None and actual is None:
            continue
        if expected is None:
            raise ValueError(f"CPU subset {subset}: unavailable in stock")
        cpu, selected = compare(expected, actual, subset)
        masks[subset] = cpu
        if subset in (1, 8):
            filters[subset] = b"".join(v for k, v in expected.items() if k[0] == "filter")
        if any(selected):
            special = records(drivers[0], subset, True)
            compare(special, records(drivers[1], subset, True), subset, selected_only=True)
            if tuned:
                compare(expected, records(tuned, subset), subset, selected_only=True)
                compare(special, records(tuned, subset, True), subset, selected_only=True)
        print(f"subset {subset:02}, flags 0x{cpu:x}, overrides {selected.hex()}, {len(actual) - 1} raw buffers exact")
    if set(filters) == {1, 8}:
        a, b = filters[1], filters[8]
        print("SSE and FMA3 select distinct reductions on",
              sum(a[i:i+4] != b[i:i+4] for i in range(0, len(a), 4)), "filter result words")
    if tuned:
        print("Selected overrides also match nonfinite inputs and -march=native compilation")
    if len(masks) < 2 or 16 not in masks:
        raise ValueError("product did not run both its baseline and native CPU dispatch")

    for sample in ("04", "06"):
        source = samples / "aac" / f"al_sbr_ps_{sample}_new.mp4"
        for subset in (0, 1, 2, 4, 8, 15, 16):
            if subset not in masks:
                continue
            flags = [] if subset == 16 else ["-cpuflags", str(masks[subset])]
            args = ["-v", "error", "-nostdin", "-xerror", *flags, "-threads", "1", "-i", source,
                    "-map", "0:a:0", "-c:a", "pcm_f32le", "-f", "f32le", "pipe:1"]
            expected, actual = [subprocess.check_output([b / "ffmpeg", *args]) for b in (stock, checked)]
            if not expected or actual != expected:
                raise ValueError(f"{source.name}, subset {subset}: decoded float PCM differs")
            print(f"{source.name} subset {subset}: {len(actual) // 4} decoded float samples exact")
        target = f"aac-al_sbr_ps_{sample}_ur"
        subprocess.run(["make", f"SAMPLES={samples}", "fate-" + target], cwd=checked, check=True)
        if (checked / "tests/data/fate" / (target + ".rep")).read_text().split(":")[:2] != [target, "0"]:
            raise ValueError(f"{target}: missing successful FATE report")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--exports", type=Path, help="Recompile the generated selected workers with -march=native.")
    p.add_argument("--runtime", type=Path, help="Core runtime headers used by those exports.")
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    if a.exports and not a.runtime:
        p.error("--exports requires --runtime")
    with tempfile.TemporaryDirectory() as tmp:
        validate(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), Path(tmp),
                 a.exports.resolve() if a.exports else None, a.runtime, a.cc)
