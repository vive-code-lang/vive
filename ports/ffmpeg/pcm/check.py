"""Compare the pinned registered PCM encoders and decoders to independent sample math."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import platform
import random
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from pcm import build as builder
from avclient import client_link
from reference import REVISION


def samples(bits, count, seed):
    maximum = (1 << bits) - 1
    sign = 1 << (bits - 1)
    edges = [0, 1, 2, sign - 2, sign - 1, sign, sign + 1, maximum - 1, maximum]
    if bits in (32, 64):
        mantissa = 23 if bits == 32 else 52
        inf = sign - (1 << mantissa)
        edges += [inf, inf | sign, inf + 1, inf + (1 << (mantissa - 1)),
                  (inf + 1) | sign, (1 << mantissa) - 1]
    rng = random.Random(seed)
    return (edges + [rng.getrandbits(bits) for _ in range(count)])[:count]


def convert(raw, kind, width, endian, encode):
    wire = width // 8
    native = 4 if width == 24 else wire
    src_width = native if encode else wire
    result = bytearray()
    for pos in range(0, len(raw), src_width):
        data = raw[pos:pos + src_width]
        if kind == "f":
            result.extend(data if sys.byteorder == endian else data[::-1])
        elif encode:
            n = int.from_bytes(data, sys.byteorder, signed=width != 8)
            if width == 8:
                n -= 128
            elif width == 24:
                n >>= 8
            if kind == "u":
                n += 1 << (width - 1)
            result.extend(n.to_bytes(wire, endian, signed=kind == "s"))
        else:
            n = int.from_bytes(data, endian, signed=kind == "s")
            if kind == "u":
                n -= 1 << (width - 1)
            if width == 8:
                n += 128
            elif width == 24:
                n <<= 8
            result.extend(n.to_bytes(native, sys.byteorder, signed=width != 8))
    return bytes(result)


def client(build, output, archive=None):
    line = client_link(build)
    if archive:
        line[line.index("-lvive_linear_pcm")] = archive
    i = line.index("ffprobe_g")
    line[i:i + 1] = [output, "-std=c11", "-I", build, "-I", (build / "src").resolve(), HERE / "api.c"]
    subprocess.run(line, cwd=build, check=True)
    return output


def call(exe, direction, codec, ch, raw, fault=False, narrow_source=False):
    env = {**os.environ, "VIVE_PCM_TRACE": "1"}
    if narrow_source:
        env["PCM_API_NARROW_SOURCE"] = "1"
    if fault:
        env["VIVE_PCM_SHORT"] = direction
    p = subprocess.run([exe, direction, "pcm_" + codec, str(ch), str(len(raw))],
                       input=raw, env=env, capture_output=True, check=True)
    lines = p.stderr.decode().splitlines()
    got, = [line for line in lines if line.startswith("PCM_API ")]
    traces = [tuple(line.split()[1:]) for line in lines if line.startswith("VIVE_PCM ")]
    return p.stdout, tuple(map(int, got.split()[1:])), traces


def registered(name, clients):
    kind = name[0]
    width = int(re.search(r"\d+", name)[0])
    wire, native = width // 8, (4 if width == 24 else width // 8)
    endian = "big" if "be" in name else "little"
    counts = {"codec": "pcm_" + name, "encode_samples": 0, "decode_samples": 0,
              "trace_calls": 0, "refusals": 0, "partial_packets": 0, "undersized_frames": 0}
    for ch in (1, 2, 9):
        planes = ch if "_planar" in name else 1
        for encode in (False, True):
            direction = "encode" if encode else "decode"
            size, order = (native, sys.byteorder) if encode else (wire, endian)
            total = (1 << width) if ch == 1 and width <= 16 else 37 * ch
            values = range(total) if ch == 1 and width <= 16 else samples(size * 8, total, width + ch + encode)
            raw = b"".join(n.to_bytes(size, order) for n in values)
            expected = convert(raw, kind, width, endian, encode)
            stock, vive, hook = [call(exe, direction, name, ch, raw) for exe in clients]
            assert stock[:2] == vive[:2] == hook[:2], (name, ch, direction, stock[1], vive[1], hook[1])
            assert stock[0] == expected and stock[1][0:2] == (0, 0) and stock[1][2] < 0, (name, ch, direction, stock[1])
            assert stock[1][3:] == (total // ch, 17), (name, ch, direction, stock[1])
            assert stock[2] == vive[2] == []
            assert hook[2] == [(direction, str(p), str(planes), str(len(expected) // planes)) for p in range(planes)]
            counts["trace_calls"] += planes
            counts[direction + "_samples"] += total
            if ch == 9:
                short, status, traces = call(clients[2], direction, name, ch, raw, True)
                assert short == b"" and min(status[:2]) < 0 and status[1] < 0 and traces == hook[2], (name, direction, status)
                counts["refusals"] += 1
                if encode:
                    for exe in clients[1:]:
                        data, status, _ = call(exe, direction, name, ch, raw, narrow_source=True)
                        assert data == b"" and min(status[:2]) < 0 and status[1] < 0, (name, status)
                    counts["undersized_frames"] += 1
    ch = 2
    for n in (ch * wire - 1, 2 * ch * wire + 1):
        raw = bytes(range(n))
        outcomes = [call(c, "decode", name, ch, raw)[:2] for c in clients]
        assert outcomes[0] == outcomes[1] == outcomes[2], (name, n, [x[1] for x in outcomes])
        if n < ch * wire:
            assert outcomes[0][0] == b"" and min(outcomes[0][1][:2]) < 0
        else:
            assert len(outcomes[0][0]) == 2 * ch * native
        counts["partial_packets"] += 1
    return counts


def spans(build, tmp):
    shared = tmp / ("pcm.dylib" if sys.platform == "darwin" else "pcm.so")
    flag = "-dynamiclib" if sys.platform == "darwin" else "-shared"
    subprocess.run([os.environ.get("CC", "cc"), flag, *sorted((build / "link").glob("pcm_*.o")), "-o", shared], check=True)
    lib, tested = ctypes.CDLL(str(shared)), {}
    word = ctypes.c_uint64
    for name in builder.MAPS:
        fn = getattr(lib, "vive_" + name)
        fn.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t, word, ctypes.POINTER(word)]
        fn.restype = ctypes.c_bool
        if name == "pcm_u8":
            src_bytes = dst_bytes = 1
            orders = "ll"
        else:
            fmt, orders = name.split("_")[1:]
            src_bytes, dst_bytes = (3, 4) if fmt == "unpack24" else (4, 3) if fmt == "pack24" else (int(fmt) // 8,) * 2
        order = {"b": "big", "l": "little"}
        src = (ctypes.c_uint8 * 40)(*range(40))
        dst = (ctypes.c_uint8 * 64)(*([0xA5] * 64))
        length = 3 * src_bytes
        result_size = 3 * dst_bytes
        expected = bytearray()
        for i in range(3):
            off = 1 + i * src_bytes
            v = int.from_bytes(bytes(src[off:off + src_bytes]), order[orders[0]])
            if src_bytes == 3:
                v = (v ^ 0x80) << 8
            elif dst_bytes == 3:
                v = (v >> 8) ^ 0x80
            else:
                v ^= 0x80
            expected.extend(v.to_bytes(dst_bytes, order[orders[1]]))
        out = word(999)
        assert fn(ctypes.byref(src, 1), length, ctypes.byref(dst, 1), result_size + 4, 0x80, ctypes.byref(out)) and out.value == result_size, name
        assert bytes(dst) == b'\xa5' + expected + b'\xa5' * (63 - result_size), name
        before, source = bytes(dst), bytes(src)
        cases = [(ctypes.byref(src, 1), length, ctypes.byref(dst, 1), result_size - 1),
                 (ctypes.byref(src, 1), length, ctypes.byref(src, 2), result_size)]
        if src_bytes > 1:
            cases.append((ctypes.byref(src, 1), length - 1, ctypes.byref(dst, 1), result_size))
        for args in cases:
            out.value = 999
            assert not fn(*args, 0x80, ctypes.byref(out)) and out.value == 999
            assert bytes(dst) == before and bytes(src) == source, name
        out.value = 999
        assert fn(None, 0, None, 0, 0x80, ctypes.byref(out)) and out.value == 0, name
        tested[name] = {"refusal_cases": len(cases)}
    return tested


def pipe(builds):
    order = bytes.fromhex("0000 8000 ffff 7fff")
    expected = bytes.fromhex("0080 0000 ff7f ffff")
    for build in builds:
        r = subprocess.run([build / "ffmpeg", "-loglevel", "error", "-f", "u16be", "-ar", "48000",
                            "-ch_layout", "stereo", "-i", "pipe:0", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"],
                           input=order, capture_output=True, check=True)
        assert r.stdout == expected
    return {"input_u16be": order.hex(), "output_s16le": expected.hex()}


def coexist(checked, legacy_stock, tmp):
    hybrid, stock = client(checked, tmp / "combined"), client(legacy_stock, tmp / "legacy-stock")
    rows = []
    for name in ("s24be", "s24le", "u16be", "s16be_planar", "alaw", "mulaw"):
        in_family = name not in ("s24be", "alaw", "mulaw")
        for direction in ("encode", "decode"):
            wire = 3 if "24" in name else 1 if name in ("alaw", "mulaw") else 2
            native = 4 if "24" in name else 2
            raw = bytes(range(12 * (native if direction == "encode" else wire)))
            expected = call(stock, direction, name, 2, raw)
            output, state, trace = call(hybrid, direction, name, 2, raw)
            assert (output, state) == expected[:2] and bool(trace) == in_family
            refused = call(hybrid, direction, name, 2, raw, True)
            if in_family:
                assert refused[0] == b"" and refused[1][1] < 0
            else:
                assert refused[:2] == (output, state)
            rows.append({"codec": "pcm_" + name, "direction": direction, "family_calls": len(trace)})
    return rows


def imports(build):
    listing = subprocess.check_output(["nm", "-u", build / "libavcodec/pcm.o"], text=True)
    return sorted(s for s in (r.split()[-1].lstrip("_") for r in listing.splitlines() if r.strip())
                  if s.startswith("vive_"))


def changed_scalars(build, core, tmp, canonical, source=HERE / "linear.vive"):
    # Relink the identical AVCodec object; change only the checked sample source.
    src = tmp / "marker.vive"
    # The alternate file lives in scratch. Keep its relative source imports resolving to the same modules.
    text = re.sub(r"(?m)^(\s*import\s+)([^\s#]+\.vive)",
                  lambda m: m[1] + os.path.relpath((source.parent / m[2]).resolve(), tmp.resolve()), source.read_text())
    src.write_text(text.replace(
        "  xor sample sample bias\n", "  xor sample sample bias\n  xor sample sample 1\n"))
    lib = tmp / "marker"
    builder.library(lib, core / ".lake/build/bin/nativeC", os.environ.get("CC", "cc"), core / "runtime", src)
    variant = client(build, tmp / "marker-api", lib / "libvive_linear_pcm.a")
    observations = {}
    for name in builder.PACKED + builder.PLANAR:
        width = int(re.search(r"\d+", name)[0])
        wire, native = width // 8, (4 if width == 24 else width // 8)
        endian = "big" if "be" in name else "little"
        ch = 9 if "planar" in name else 2
        for direction in ("encode", "decode"):
            encode = direction == "encode"
            source_width, output_width = (native, wire) if encode else (wire, native)
            order = endian if encode else sys.byteorder
            raw = bytes(i % 256 for i in range(7 * ch * source_width))
            ordinary, status, _ = call(canonical, direction, name, ch, raw)
            changed, new_status, _ = call(variant, direction, name, ch, raw)
            toggled = 256 if not encode and width == 24 else 1
            expected = b"".join((int.from_bytes(ordinary[i:i + output_width], order) ^ toggled).to_bytes(output_width, order)
                                for i in range(0, len(ordinary), output_width))
            assert status == new_status and changed == expected and changed != ordinary, (name, direction)
            observations["pcm_" + name + "/" + direction] = len(changed) // output_width
    return observations


def run(args):
    base, hooks = args.build.resolve(), args.hooks.resolve()
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        clients = [client(path, tmp / name) for path, name in [(base / "stock", "stock"), (base / "vive", "vive"), (hooks / "vive", "hooks")]]
        production_imports = imports(base / "vive")
        assert not imports(base / "stock") and production_imports == sorted("vive_" + m for m in builder.MAPS)
        result = {"ffmpeg": REVISION, "vive_compiler_revision": args.vive_revision,
                  "system": platform.system(), "architecture": platform.machine(),
                  "compiler": subprocess.check_output([os.environ.get("CC", "cc"), "--version"], text=True).splitlines()[0],
                  "codecs": [], "spans": spans(base, tmp), "object_imports": production_imports,
                  "raw_pipe": pipe((base / "stock", base / "vive", hooks / "vive"))}
        if args.combined:
            result["coexistence"] = coexist(args.combined.resolve(), args.legacy_stock.resolve(), tmp)
            result["combined_imports"] = imports(args.combined.resolve())
            assert set(result["combined_imports"]) == set(production_imports) | {
                "vive_" + direction + "_" + codec for direction in ("encode", "decode") for codec in ("alaw", "mulaw", "s24be")}

        if args.source_control:
            result["source_only_perturbation"] = changed_scalars(base / "vive", args.source_control.resolve(), tmp, clients[1])
        for name in builder.PACKED + builder.PLANAR:
            result["codecs"].append(registered(name, clients))
            print("verified pcm_" + name, flush=True)
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Verified {len(result['codecs'])} registered encoder/decoder pairs and {len(result['spans'])} checked maps.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", type=Path, required=True)
    p.add_argument("--hooks", type=Path, required=True)
    p.add_argument("--report", type=Path)
    p.add_argument("--vive-revision", help="Git revision used to build the PCM nativeC compiler")
    p.add_argument("--source-control", type=Path, help="Frozen Core source, runtime and nativeC for the scalar perturbation")
    p.add_argument("--combined", type=Path, help="Instrumented FFmpeg built with G.711, PCM24 and linear PCM")
    p.add_argument("--legacy-stock", type=Path, help="Pinned stock FFmpeg build with G.711 enabled")
    args = p.parse_args()
    if bool(args.combined) != bool(args.legacy_stock):
        p.error("--combined and --legacy-stock must be used together")
    run(args)
