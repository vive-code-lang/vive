"""Compare both registered PS DSP tables with FFmpeg's portable functions and decoded media."""
import argparse
from io import BytesIO
from pathlib import Path
import array
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from upstream.avclient import client_link
from aac.sbr.ps_reconstruction.dsp.build import LAYOUT, roots


def probe(product, tmp, kind, *, ieee=False):
    cmd = client_link(product)
    exe = tmp / (product.name + "-" + kind + ("-ieee" if ieee else ""))
    cmd[1:1] = ["-I", product, "-I", product / "src", f"-DUSE_FIXED={int(kind == 'fixed')}", HERE / "probe.c"]
    if ieee:
        cmd.insert(1, "-DPS_IEEE_EDGES")
    cmd[cmd.index("-o") + 1] = exe
    subprocess.run(cmd, check=True, cwd=product)
    stream = BytesIO(subprocess.check_output([exe]))
    rows = {}
    while header := stream.readline():
        name, index, length = header.split()
        value = stream.read(int(length))
        if len(value) != int(length):
            raise ValueError("short callback output")
        rows[name.decode(), int(index)] = value
    return rows


def verify(stock, checked, samples, tmp):
    for kind in ("fixed", "float"):
        names = {"vive_" + n for n in (*LAYOUT, *roots(kind))}
        imports = subprocess.check_output(["nm", "-u", checked / f"libavcodec/aacpsdsp_{kind}.o"], text=True)
        actual = {line.split()[-1].lstrip("_") for line in imports.splitlines() if line.strip()}
        if not names.issubset(actual):
            raise ValueError(f"{kind} missing checked callback imports: {sorted(names - actual)}")
        native, surface = [probe(build, tmp, kind) for build in (stock, checked)]
        if not native or set(native) != set(surface):
            raise ValueError("different callback sequences")
        for key in native:
            if surface[key] != native[key]:
                a, b = (array.array("I", v) for v in (native[key], surface[key]))
                i = next(j for j in range(len(a)) if a[j] != b[j])
                raise ValueError(f"{kind} {key}, word {i}: native {a[i]:08x}, Surface {b[i]:08x}")
        print(f"{kind}: {len(native)} complete callback and delay-state outputs match stock portable arithmetic")

    # ISO C permits a different quiet-NaN sign or payload. Preserve the
    # whole word for finite values, infinities, zero signs and signaling
    # payloads copied through unchanged.
    native, surface = [probe(build, tmp, "float", ieee=True) for build in (stock, checked)]
    quiet_payloads = 0
    for key, expected in native.items():
        a, b = (array.array("I", values) for values in (expected, surface[key]))
        for index, (x, y) in enumerate(zip(a, b)):
            if x == y:
                continue
            if (x & 0x7fc00000) != 0x7fc00000 or (y & 0x7fc00000) != 0x7fc00000:
                raise ValueError(f"scalar IEEE {key}, word {index}: native {x:08x}, Surface {y:08x}")
            quiet_payloads += 1
    print(f"scalar IEEE controls matched, {quiet_payloads} quiet-NaN payload/sign differences")

    for name in ("04", "06"):
        source = samples / "aac" / f"al_sbr_ps_{name}_new.mp4"
        for decoder in ("aac", "aac_fixed"):
            for flags in (["-cpuflags", "0"], []):
                args = [*flags, "-threads", "1", "-c:a", decoder, "-i", source, "-map", "0:a:0",
                        "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"]
                native, surface = [subprocess.check_output([b / "ffmpeg", "-nostdin", "-v", "error", "-xerror", *args])
                                   for b in (stock, checked)]
                if not surface or len(surface) != len(native):
                    raise ValueError(f"{source.name}: decoded size differs")
                expected, actual = array.array("h", native), array.array("h", surface)
                changed = sum(a != b for a, b in zip(expected, actual))
                distance = max(abs(a - b) for a, b in zip(expected, actual))
                print(f"{source.name} {decoder}, {'portable' if flags else 'native'} CPU: "
                      f"{len(actual)} samples, {changed} changed, maximum delta {distance}")
                if changed:
                    raise ValueError(f"{source.name}: decoded samples differ")
    for name in ("04", "06"):
        target = f"aac-al_sbr_ps_{name}_ur"
        subprocess.run(["make", f"SAMPLES={samples}", "fate-" + target], cwd=checked, check=True)
        receipt = checked / "tests/data/fate" / (target + ".rep")
        if receipt.read_text().split(":")[:2] != [target, "0"]:
            raise ValueError(f"{target}: FATE report missing or failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        parser.add_argument(name, type=Path)
    a = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        verify(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), Path(directory))
