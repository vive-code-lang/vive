"""Compare registered special PCM paths with independent wire math and pinned FFmpeg."""
import argparse
import ctypes as ct
import json
import math
import os
from pathlib import Path
import platform
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from pcm.special import build
from avclient import client_link
from reference import REVISION


def client(ff, out, archive=None):
    line = client_link(ff)
    i = line.index("ffprobe_g")
    line[i:i + 1] = [out, "-std=c11", "-I", ff, "-I", (ff / "src").resolve(), HERE / "api.c"]
    if archive:
        line[line.index("-lvive_special_pcm")] = archive
    subprocess.run(line, cwd=ff, check=True)
    return out


def invoke(exe, codec, direction, channels, data, bits=16, **env):
    p = subprocess.run([exe, direction, "pcm_" + codec, str(channels), str(len(data))], input=data,
                       env=dict(os.environ, PCM_CODED_BITS=str(bits), VIVE_PCM_TRACE="1", **env), capture_output=True)
    if p.returncode:
        return p.stdout, (p.returncode,), []
    lines = p.stderr.decode().splitlines()
    state, = [line for line in lines if line.startswith("PCM_API ")]
    return p.stdout, tuple(map(int, state.split()[1:])), [s.split()[1:] for s in lines if s.startswith("VIVE_PCM ")]


def vidc(code):
    mag = ((132 + 8 * ((code >> 1) & 15)) << (code >> 5)) - 132
    return -mag if code & 1 else mag


def vidc_encoder():
    # Build the complete stock 14-bit quantizer from adjacent reconstruction levels.
    table = [255] * 16384
    j = 1
    for i in range(128):
        threshold = 8192 if i == 127 else (vidc(i ^ 255) + vidc((i + 1) ^ 255) + 4) // 8
        for v in range(j, threshold):
            table[8192 - v], table[8192 + v] = i ^ 127, i ^ 255
        j = max(j, threshold)
    table[0] = table[1]
    return table


VIDC = vidc_encoder()


def reverse16(x):
    return int(f"{x & 65535:016b}"[::-1], 2)


def scaled(x, bits):
    if (x & 0x7f800000) == 0x7f800000 and (x & 0x7fffff):
        return x | 0x400000
    f = struct.unpack("<f", x.to_bytes(4, "little"))[0]
    return int.from_bytes(struct.pack("<f", math.ldexp(f, 1 - bits)), "little")


def field_values(name, encode, ch):
    rng = random.Random(125 + ch)
    if name in ("s24daud", "vidc") and encode:
        return list(range(65536)) if ch == 1 else [rng.getrandbits(16) for _ in range(37 * ch)]
    if name == "s24daud":
        if ch == 1:
            return [(i << 4) | ((i & 15) << 20) | ((i >> 4) & 15) for i in range(65536)] + [
                (top << 20) | 0xabcd0 | lo for top in range(16) for lo in range(16)]
        return [rng.getrandbits(24) for _ in range(37 * ch)]
    if name in ("sga", "vidc"):
        return list(range(256)) if ch == 1 else [rng.getrandbits(8) for _ in range(37 * ch)]
    if name == "lxf":
        if ch == 1:
            # Each of the two positions independently covers all 20-bit values.
            return [i | (((i * 0x7fed + 0xabcd) & 0xfffff) << 20) for i in range(1 << 20)]
        return [rng.getrandbits(40) for _ in range(37 * ch)]
    bits = [0, 1, 2, 3, (1 << 23) - 1, 1 << 23, (1 << 23) + 1, 0x7f800000,
            0x7f800001, 0x7fc00000, 0x7fffffff, 0x7f7fffff, 0x3f800000]
    for exponent in range(1, 26):
        bits.extend((exponent << 23) | frac for frac in (0, 1, 2, 3, 0x3fffff, 0x400000, 0x7ffffe, 0x7fffff))
    vals = [v | sign for v in bits for sign in (0, 1 << 31)] + [rng.getrandbits(32) for _ in range(2017)]
    return vals[:len(vals) - len(vals) % ch]


def vector(name, encode, values, bits, native=sys.byteorder):
    in_width = {"s24daud": 2 if encode else 3, "sga": 1, "vidc": 2 if encode else 1,
                "lxf": 5, "f16le": 4, "f24le": 4}[name]
    in_order = native if encode else "big" if name == "s24daud" else "little"
    raw = b"".join(x.to_bytes(in_width, in_order) for x in values)
    result = bytearray()
    for x in values:
        if name == "s24daud":
            if encode:
                result.extend((reverse16(x) << 4).to_bytes(3, "big"))
            else:
                result.extend(reverse16(x >> 4).to_bytes(2, native))
        elif name == "vidc":
            if encode:
                result.append(VIDC[(x ^ 0x8000) >> 2])
            else:
                result.extend((vidc(x) & 65535).to_bytes(2, native))
        elif name == "sga":
            result.append(128 - (x & 127) if x & 128 else 128 + (x & 127))
        elif name == "lxf":
            for v in (x & 0xfffff, x >> 20):
                pattern = f"{v:020b}"
                result.extend(int((pattern * 2)[:32], 2).to_bytes(4, native))
        else:
            result.extend(scaled(x, bits).to_bytes(4, native))
    return raw, bytes(result), in_width


def suite(name, exes):
    row = dict(name="pcm_" + name, encode_samples=0, decode_samples=0, destination_refusals=0,
               short_frames=0, partial_packets=0, checked_plane_calls=0, invalid_depths=0)
    for encode in ((False, True) if name in build.ENCODERS else (False,)):
        direction = "encode" if encode else "decode"
        for ch in (1, 2, 9):
            values = field_values(name, encode, ch)
            for bits in (range(1, 25) if name in ("f16le", "f24le") else (16,)):
                raw, expected, size = vector(name, encode, values, bits)
                stock, prod, hooks = [invoke(exe, name, direction, ch, raw, bits) for exe in exes]
                assert stock[:2] == prod[:2] == hooks[:2], (name, direction, ch, bits, stock[1], prod[1], hooks[1],
                    next(((i, a, b) for i, (a, b) in enumerate(zip(stock[0], prod[0])) if a != b), None))
                n = len(values) * (2 if name == "lxf" else 1)
                assert stock[0] == expected and stock[1][:2] == (0, 0) and stock[1][3:] == (n // ch, 17), (name, bits, stock[1])
                planes = ch if name == "lxf" else 1
                assert prod[2] == stock[2] == [] and len(hooks[2]) == planes
                row["checked_plane_calls"] += planes
                row[direction + "_samples"] += n
                if ch == 9 and bits == 16:
                    refused, status, trace = invoke(exes[2], name, direction, ch, raw, bits, VIVE_PCM_SHORT=direction)
                    assert not refused and min(status[:2]) < 0 and status[1] < 0 and trace == hooks[2], (name, status)
                    row["destination_refusals"] += 1
                    if encode:
                        refused, status, _ = invoke(exes[1], name, direction, ch, raw, bits, PCM_API_NARROW_SOURCE="1")
                        assert not refused and min(status[:2]) < 0 and status[1] < 0
                        row["short_frames"] += 1
            if not encode and ch == 2:
                for n in (size * ch - 1, size * ch * 3 + 1):
                    statuses = [invoke(e, name, direction, ch, bytes(range(n)))[:2] for e in exes]
                    assert statuses[0] == statuses[1] == statuses[2], (name, n)
                    row["partial_packets"] += 1
    if name in ("f16le", "f24le"):
        for bits in (0, 25):
            rows = [invoke(e, name, "decode", 1, bytes(4), bits)[:2] for e in exes]
            assert rows[0] == rows[1] == rows[2] == (b"", (2,))
            row["invalid_depths"] += 1
    return row


def spans(base, tmp):
    shared = tmp / ("special.dylib" if sys.platform == "darwin" else "special.so")
    flag = "-dynamiclib" if sys.platform == "darwin" else "-shared"
    subprocess.run([os.environ.get("CC", "cc"), flag, *sorted((base / "link").glob("*.o")), "-o", shared], check=True)
    live, cases = ct.CDLL(str(shared)), {}
    for name in build.ENTRIES:
        codec = "s24daud" if name.startswith("daud") else "f16le" if name.startswith("scale") else name.split("_")[0]
        encode, order = "_encode_" in name, "big" if name.endswith("_b") else "little"
        scale = name.startswith("scale")
        values = [0, 1, 7, 127, 128, 255]
        raw, output, size = vector(codec, encode, values, 12, order)
        fn = getattr(live, "vive_" + name)
        word = ct.c_uint64
        fn.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_size_t] + ([word] if scale else []) + [ct.POINTER(word)]
        fn.restype = ct.c_bool
        extra = [11] if scale else []
        src = (ct.c_ubyte * (len(raw) + len(output) + 4))()
        dst = (ct.c_ubyte * (len(output) + 9))(*([0xa5] * (len(output) + 9)))
        src[1:len(raw) + 1] = raw
        n = word(999)
        assert fn(ct.byref(src, 1), len(raw), ct.byref(dst, 1), len(output) + 4, *extra, ct.byref(n)), name
        assert n.value == len(output) and bytes(dst) == b'\xa5' + output + b'\xa5' * 8, name
        refuses = [(ct.byref(src, 1), len(raw), ct.byref(dst, 1), len(output) - 1),
                   (ct.byref(src, 1), len(raw), ct.byref(src, 2), len(output))]
        if size > 1:
            refuses.append((ct.byref(src, 1), len(raw) - 1, ct.byref(dst, 1), len(output)))
        before = bytes(src), bytes(dst)
        for args in refuses:
            n.value = 999
            assert not fn(*args, *extra, ct.byref(n)) and n.value == 999 and before == (bytes(src), bytes(dst)), name
        assert fn(None, 0, None, 0, *extra, ct.byref(n)) and n.value == 0, name
        cases[name] = len(refuses)
    return cases


def changed_samples(base, core, tmp, ordinary):
    # Only the private Vive sample bodies differ. Relink the production AVCodec object unchanged.
    import re
    source = HERE / "samples.vive"
    alt = tmp / "changed.vive"
    s = re.sub(r"(?m)^(\s*import\s+)([^\s#]+\.vive)", lambda m: m[1] + os.path.relpath(
        (source.parent / m[2]).resolve(), tmp.resolve()), source.read_text())
    altered = {"daud_encode", "daud_decode", "sga_decode", "vidc_encode", "vidc_decode", "expand20", "scale_float"}
    def perturb(m):
        return m[0].replace("  return ok", "  xor sample sample 1\n  return ok") if m[1] in altered else m[0]
    alt.write_text(re.sub(r"(?ms)^private proc (\w+)\b.*?^end$", perturb, s))
    link = tmp / "perturbed"
    build.library(link, core / ".lake/build/bin/nativeC", os.environ.get("CC", "cc"), core / "runtime", alt)
    changed = client(base / "vive", tmp / "changed", link / "libvive_special_pcm.a")
    counts = {}
    for name in build.DECODERS:
        for encode in ((False, True) if name in build.ENCODERS else (False,)):
            ch, direction = 2, "encode" if encode else "decode"
            values = [0, 1, 127, 128, 254, 255, 42, 37] * ch
            raw, model, _ = vector(name, encode, values, 16)
            original, status, _ = invoke(ordinary, name, direction, ch, raw)
            alternative, new_status, _ = invoke(changed, name, direction, ch, raw)
            out_width = len(model) // (len(values) * (2 if name == "lxf" else 1))
            order = "big" if name == "s24daud" and encode else sys.byteorder
            expected = b"".join((int.from_bytes(model[i:i + out_width], order) ^ 1).to_bytes(out_width, order)
                                for i in range(0, len(model), out_width))
            assert original == model and alternative == expected and original != alternative and status == new_status, name
            counts["pcm_" + name + "/" + direction] = len(model) // out_width
    return counts


def imports(ff):
    raw = subprocess.check_output(["nm", "-u", ff / "libavcodec/pcm.o"], text=True)
    return sorted(x for x in (line.split()[-1].lstrip("_") for line in raw.splitlines() if line.strip()) if x.startswith("vive_"))


def combined(ff, stock, tmp, ordinary):
    multi, legacy = client(ff, tmp / "combined"), client(stock, tmp / "legacy")
    rows = []
    for name in (*build.DECODERS, "s24le", "s24be", "alaw", "mulaw"):
        for encode in ((False, True) if name in (*build.ENCODERS, "s24le", "s24be", "alaw", "mulaw") else (False,)):
            direction = "encode" if encode else "decode"
            if name in build.DECODERS:
                raw = vector(name, encode, [0, 1, 7, 128, 254, 255] * 2, 16)[0]
                baseline = invoke(ordinary, name, direction, 2, raw)[:2]
            else:
                native, wire = (4, 3) if name.startswith("s24") else (2, 1)
                raw = bytes(range(12 * (native if encode else wire)))
                baseline = invoke(legacy, name, direction, 2, raw)[:2]
            output, state, trace = invoke(multi, name, direction, 2, raw)
            assert (output, state) == baseline, (name, direction)
            checked_here = name in build.DECODERS or name == "s24le"
            short = invoke(multi, name, direction, 2, raw, VIVE_PCM_SHORT=direction)
            assert bool(trace) == checked_here and (not short[0] if checked_here else short[:2] == baseline)
            rows.append({"name": "pcm_" + name, "direction": direction, "method": "family" if checked_here else "prior callback"})
    return rows


def run(a):
    base, hooks = a.build.resolve(), a.hooks.resolve()
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        exes = [client(ff, tmp / label) for ff, label in ((base / "stock", "stock"), (base / "vive", "vive"), (hooks / "vive", "hooks"))]
        result = {"ffmpeg": REVISION, "compiler_revision": a.vive_revision, "architecture": platform.machine(),
                  "codecs": [], "vidc_encode_codes": sorted(set(VIDC)), "direct_spans": spans(base, tmp),
                  "stock_imports": imports(base / "stock"), "production_imports": imports(base / "vive")}
        native_suffix = "_l" if sys.byteorder == "little" else "_b"
        assert result["stock_imports"] == [] and result["production_imports"] == sorted("vive_" + n for n in build.ENTRIES
                           if n.endswith(native_suffix) or n == "sga_decode_u8")
        if a.core:
            result["source_only_perturbation"] = changed_samples(base, a.core.resolve(), tmp, exes[1])
        if a.combined:
            result["combined"] = combined(a.combined.resolve(), a.legacy_stock.resolve(), tmp, exes[1])
            result["combined_imports"] = imports(a.combined.resolve())
        for name in build.DECODERS:
            result["codecs"].append(suite(name, exes))
            print("verified pcm_" + name, flush=True)
        if a.report:
            a.report.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", type=Path, required=True)
    p.add_argument("--hooks", type=Path, required=True)
    p.add_argument("--vive-revision")
    p.add_argument("--report", type=Path)
    p.add_argument("--core", type=Path)
    p.add_argument("--combined", type=Path)
    p.add_argument("--legacy-stock", type=Path)
    args = p.parse_args()
    if bool(args.combined) != bool(args.legacy_stock):
        p.error("--combined and --legacy-stock must be supplied together")
    run(args)
