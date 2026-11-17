"""Compare HEVC weight and long-term reference syntax, including partial writes on invalid input."""
import argparse
import random
import shutil
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from h26x.hevc_cu.check import compile_decoder
from h26x.hevc_scaling.check import relink, ue, se
from h26x.hevc_slice_refs.build import library, ROOTS


def fixed(value, width):
    return format(value, f"0{width}b") if width else ""


def weights(rng, chroma, n0, n1, bi, luma, delta, bad):
    bits = ue(luma) + (se(delta) if chroma else "")
    for li, count in enumerate((n0, n1) if bi else (n0,)):
        ym, cm = (rng.getrandbits(count) for _ in range(2))
        bits += fixed(ym, count) + (fixed(cm, count) if chroma else "")
        for i in range(count):
            mask = 1 << (count - i - 1)
            if ym & mask:
                bits += se(128 if bad == "luma" and i == 0 else rng.choice((-128, -8, 0, 127)))
                bits += se(rng.randrange(-200, 201))
            if chroma and cm & mask:
                for plane in range(2):
                    bits += se(-129 if bad == "chroma" and li == plane else rng.choice((-128, -1, 2, 127)))
                    bits += se(131073 if bad == "offset" and i == 0 else rng.choice((-393, -128, 0, 129, 513)))
    return bits


def cases():
    rng = random.Random(2390811)
    for i in range(640):
        chroma = i % 4
        luma = rng.choice((0, 1, 5, 7, 8))
        delta = rng.choice((-8, -1, 0, 1, 3, 9))
        n0, n1 = rng.randrange(1, 17), rng.randrange(1, 17)
        bi = i % 3 != 0
        bad = rng.choice(("", "", "luma", "chroma", "offset"))
        bits = weights(rng, chroma, n0, n1, bi, luma, delta, bad)
        yield (0, chroma, n0, n1, int(bi), i % 8, 0), bits, i % 8
        if i % 11 == 0:
            yield (0, chroma, n0, n1, int(bi), i % 8, 0), bits[:rng.randrange(len(bits))], (i + 3) % 8
    for i in range(720):
        entries = rng.choice((0, 1, 3, 5, 8, 16, 31, 32))
        supplied = rng.randrange(entries + 1) if entries else 0
        local = rng.choice((0, 1, 2, 8, 32, 33))
        if i % 23 == 0 and entries:
            supplied = entries + 1
        shift = rng.choice((4, 6, 10, 16))
        current = rng.choice((-500, -16, 0, 15, 8903))
        lsb = current & ((1 << shift) - 1)
        bits = (ue(supplied) if entries else "") + ue(local)
        for j in range(supplied + local):
            if j < supplied:
                bits += fixed(rng.getrandbits((entries - 1).bit_length()), (entries - 1).bit_length())
            else:
                bits += fixed(rng.getrandbits(shift), shift) + str(rng.randrange(2))
            high = rng.randrange(2)
            bits += str(high) + (ue(rng.choice((0, 1, 3, 127, 65535, 1 << 28))) if high else "")
        header = (1, int(i % 13 != 0), entries, shift, current & 0xffffffff, lsb, rng.getrandbits(32))
        yield header, bits, i % 8
        if i % 7 == 0:
            yield header, bits[:rng.randrange(len(bits))], (i + 5) % 8


def compare(probes):
    inputs = list(cases())
    wire = bytearray()
    for (mode, *params), raw, start in inputs:
        bits = "1" * start + raw
        wire.extend(struct.pack("=9I", mode, start, len(bits), *params))
        size = (len(bits) + 7) // 8
        wire.extend(int(bits.ljust(size * 8, "0") or "0", 2).to_bytes(size, "big"))
    a, b = (subprocess.run([probe], input=wire, check=True, capture_output=True) for probe in probes)
    assert a.stderr == b.stderr, "HEVC weight diagnostics differ"
    at = success = 0
    for i, (header, raw, start) in enumerate(inputs):
        size = 400 if header[0] == 0 else 204
        expected = a.stdout[at:at + size]
        actual = b.stdout[at:at + size]
        if expected != actual:
            j = next(j for j, (x, y) in enumerate(zip(expected, actual)) if x != y)
            raise AssertionError((i, header, start, raw, j, expected[:16], actual[:16]))
        success += struct.unpack_from("=i", expected)[0] == 0
        at += size
    assert at == len(a.stdout) == len(b.stdout) and 0 < success < len(inputs)
    print(f"{len(inputs)} slice syntax cases matched, {success} accepted and {len(inputs) - success} refused", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--native", type=Path, default=PORT.parents[1] / "core/.lake/build/bin/nativeC")
    parser.add_argument("streams", type=Path, nargs="*")
    args = parser.parse_args()
    stock, out = args.stock.resolve(), args.out.resolve()
    source = (stock / "src").resolve()
    rel = Path("libavcodec/hevc/hevcdec.c")
    changed = out / "source" / rel
    changed.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source / rel, changed)
    subprocess.run(["git", "apply", "--include=" + str(rel), HERE / "ffmpeg.patch"], cwd=out / "source", check=True)
    original = (source / rel).read_text()
    first = original.index("static int pred_weight_table(")
    last = original.index("\n}", original.index("static int decode_lt_rps(", first)) + 2
    (out / "stock_refs.h").write_text(original[first:last] + "\n")
    link = out / "link"
    archive = library(link, args.native.resolve(), args.cc, PORT.parents[1] / "core/runtime")
    obj = out / "hevcdec.o"
    compile_decoder(stock, source, changed, obj, ["-DCONFIG_LIBVIVE_HEVC_SLICE_REFS=1", "-I", link])
    imports = subprocess.check_output(["nm", "-u", obj], text=True)
    assert all("vive_" + n in imports for n in ROOTS)
    exe = out / "ffmpeg"
    relink(stock, obj, exe, (archive,))
    probes = []
    for mode in ("stock", "checked"):
        probe = out / (mode + "-syntax")
        obj = probe.with_suffix(".o")
        flags = ["-I", link, "-I", out, "-DVIVE_TEST_REFS=" + str(int(mode == "checked"))]
        compile_decoder(stock, source, HERE / "probe.c", obj, flags)
        relink(stock, obj, probe, (archive,) if mode == "checked" else (), probe=True)
        probes.append(probe)
    compare(probes)
    for stream in args.streams:
        command = ["-v", "error", "-threads", "1", "-f", "hevc", "-i", stream, "-f", "framemd5", "-"]
        a, b = (subprocess.check_output([program, *command]) for program in (stock / "ffmpeg", exe))
        count = sum(line.startswith(b"0,") for line in a.splitlines())
        assert count and a == b, stream
        print(f"{stream.name}: {count} frame records matched", flush=True)


if __name__ == "__main__":
    main()
