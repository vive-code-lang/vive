"""Compare public RLS graphs, separating the defined stock domain from padded startup."""
import argparse
from pathlib import Path
import shlex
import shutil
import struct
import subprocess
import tempfile

from avfilter.adaptive.check import compare_cli, graph, samples
from avfilter.audio_mix.qualify import build_driver, run_driver

HERE = Path(__file__).resolve().parent


def reference_object(stock, out):
    """Keep the pinned filter and its build flags; zero only the invalid coefficient prefix."""
    source = (stock / "src/libavfilter").resolve()
    for name in ("af_arls.c", "arls_template.c"):
        shutil.copyfile(source / name, out / name)
    subprocess.run(["patch", "-s", "-p0", "-i", HERE / "warmup-reference.patch"], cwd=out, check=True)
    lines = subprocess.check_output(["make", "-Bns", "V=1", "libavfilter/af_arls.o"], cwd=stock, text=True).splitlines()
    command, = [shlex.split(line) for line in lines if " -c " in line and "/af_arls.c" in line]
    index = next(i for i, value in enumerate(command) if value.endswith("/af_arls.c"))
    obj = out / "bounded-arls.o"
    command[index] = out / "af_arls.c"
    command[command.index("-o") + 1] = obj
    subprocess.run([*command, "-I" + str(source)], cwd=stock, check=True)
    return obj


def cases(orders):
    for fmt in ("fltp", "dblp"):
        for cpu in ("native", "scalar"):
            for rounding in ("near", "up", "down", "zero"):
                for order, mode in zip(orders, ("e", "o", "n", "d", "e", "o")):
                    options = f"order={order}:out_mode={mode}:lambda=0.875:delta=1.25"
                    yield ("arls", fmt, 2, options, 0, cpu, rounding, "49:5", "61:11")


def compare_traces(label, reference, candidate, scenarios, out):
    expected = run_driver(reference, scenarios)
    actual = run_driver(candidate, scenarios)
    for case, baseline, result in zip(scenarios, expected, actual):
        if baseline != result:
            (out / "expected.trace").write_bytes(baseline)
            (out / "actual.trace").write_bytes(result)
            raise ValueError(f"{label} differs for {case}")
    return len(scenarios)


def colliding_nan_inputs(pcm):
    """Carry distinct NaNs into the same gain update after the filter has adapted."""
    width = 4 if pcm == "f32le" else 8
    encode = struct.Struct("<f" if width == 4 else "<d").pack
    exponent = 0x7f800000 if width == 4 else 0x7ff0000000000000
    quiet = 1 << (22 if width == 4 else 51)
    sign = 1 << (width * 8 - 1)
    inputs = bytearray(), bytearray()
    for pos in range(35):
        for ch in range(4):
            if pos in (9, 27):
                source = exponent | (0x11 + 11 * ch)
                desired = exponent | (0x41 + 5 * ch)
                collisions = [(quiet | source, sign | quiet | desired), (source, sign | quiet | desired),
                              (sign | source, desired), (0, quiet | desired)]
                pair = collisions[ch if pos == 9 else 3 - ch]
                data = (v.to_bytes(width, "little") for v in pair)
            else:
                data = (encode(((13 * pos + 5 * ch) % 23 - 11) / 32),
                        encode(((7 * pos + 11 * ch) % 19 - 9) * 3 / 64))
            for plane, word in zip(inputs, data):
                plane.extend(word)
    return inputs


def check(stock, vive, out):
    out.mkdir(parents=True, exist_ok=True)
    stock, vive, out = stock.resolve(), vive.resolve(), out.resolve()
    reference = build_driver(stock, out / "stock-arls")
    bounded = build_driver(stock, out / "bounded-arls", extra_objects=(reference_object(stock, out),))
    candidate = build_driver(vive, out / "vive-arls")
    defined = list(cases((15, 16, 31, 32)))
    warmup = list(cases((1, 2, 14, 17, 30, 33)))
    for fmt in ("fltp", "dblp"):
        defined.extend([
            ("arls", fmt, 10, "order=16:enable=between(n,1,4)", 0, "native", "stream", "61:7", "53:9"),
            ("arls", fmt, 1, "order=16:lambda=0:delta=0", 0, "native", "stream", "19:4", "23:3"),
            ("arls", fmt, 1, "order=16", 0, "native", "stream", "0:3", "11:5"),
        ])
    stock_count = compare_traces("unmodified stock", reference, candidate, defined, out)
    warmup_count = compare_traces("bounded reference", bounded, candidate, warmup, out)

    executables = (stock / "ffmpeg", vive / "ffmpeg")
    paths = (out / "input.pcm", out / "desired.pcm")
    outputs = refusals = 0
    for fmt, pcm in (("fltp", "f32le"), ("dblp", "f64le")):
        for i, path in enumerate(paths):
            path.write_bytes(samples(pcm, 2, 79, i, False))
        for order, mode in ((15, "i"), (16, "d"), (31, "o"), (32, "n"), (16, "e")):
            opts = f"order={order}:out_mode={mode}:lambda=0.9375:delta=0.75"
            program = graph(fmt, 7, "arls", opts)
            raw = compare_cli(executables, pcm, paths, 2, program, pcm, threads=2)
            if mode in ("i", "d") and raw != paths[mode == "d"].read_bytes():
                raise ValueError(f"{mode} did not forward the selected stream")
            compare_cli(executables, pcm, paths, 2, program, "framecrc", threads=2)
            outputs += 2
        cmd = ",asendcmd=c='0.0004 arls lambda 0.75;0.0008 arls out_mode d'"
        compare_cli(executables, pcm, paths, 2, graph(fmt, 7, "arls", "order=16", cmd), pcm)
        outputs += 1
        compare_cli(executables, pcm, paths, 2, graph(fmt, 7, "arls", "order=0"), pcm, valid=False)
        refusals += 1
        for path, data in zip(paths, colliding_nan_inputs(pcm)):
            path.write_bytes(data)
        compare_cli(executables, pcm, paths, 4, graph(fmt, 7, "arls", "order=15:out_mode=e:lambda=0.875:delta=1.25"), pcm)
        outputs += 1
    print(f"{stock_count} unmodified-stock and {warmup_count} bounded-reference public graph traces matched")
    print(f"{outputs} stock PCM/FRAMECRC outputs and {refusals} option refusals matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.out:
        check(args.stock, args.vive, args.out)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            check(args.stock, args.vive, Path(tmp))
