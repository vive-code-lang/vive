"""Compare Shorten Rice values, bit cursors and registered SHN scores against the actual FFmpeg reader."""
import argparse
import ctypes as C
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
sys.path.insert(0, str(CORE / "bench/bit-reader"))
from check_le import guarded
from upstream.avclient import client_link
from upstream.registered_client import compile_recipe
from shorten.fixtures import packed, prefix


def build(stock, work, native):
    entry = work / "reader.vive"
    entry.write_text("import " + os.path.relpath(HERE / "rice.vive", work.resolve()) + """
places: word
fn result src:bytes edit pos, limit width sign -> bits next
  if sign
    raw = shn_sr(src, edit pos, limit, width)?
  else
    raw = shn_ur(src, edit pos, limit, width)?
  return raw, pos
""")
    sources = []
    for path, name in ((entry, "result"), (HERE / "format/probe.vive", "shorten_probe")):
        dest = work / (name + ".c")
        with dest.open("wb") as out:
            subprocess.run([native, "export", path, name, "vive_" + name], check=True, stdout=out)
        sources.append(dest)
    cc = compile_recipe(stock, Path("libavformat/shortendec.c"))[0]
    shared = work / "checked.so"
    subprocess.run([cc, "-std=c11", "-O2", "-shared", "-fPIC", "-I", CORE / "runtime", *sources, "-o", shared],
                   check=True)
    source = HERE / "format/reader_oracle.c"
    original, probe = work / "native.so", work / "stock-probe"
    headers = ["-std=c11", "-DHAVE_AV_CONFIG_H", "-I", stock, "-I", (stock / "src").resolve()]
    subprocess.run([cc, *headers, "-O2", "-shared", "-fPIC", source, stock / "libavutil/libavutil.a",
                    "-o", original], cwd=stock, check=True)
    link = client_link(stock)
    i = link.index("ffprobe_g")
    link[i:i+1] = [probe, *headers, "-DSHN_PROBE=1", source]
    subprocess.run(link, cwd=stock, check=True)
    return C.CDLL(str(shared)), C.CDLL(str(original)), probe


def check(checked, stock, native_probe, original):
    ptr, word, out = C.c_void_p, C.c_uint64, C.POINTER(C.c_uint64)
    rice, known = checked.vive_result, stock.native_short_rice
    rice.argtypes = [ptr, C.c_size_t, word, word, word, word, out, out]
    rice.restype = C.c_bool
    known.argtypes = [ptr, C.c_int, C.c_int, C.c_int, C.c_int, C.POINTER(C.c_int)]
    known.restype = C.c_uint32
    score = checked.vive_shorten_probe
    score.argtypes, score.restype = [ptr, C.c_size_t, out], C.c_bool
    rng = random.Random(371)
    counts = dict(rice_value_and_cursor=0, short_loan=0, registered_probe=0)
    for logical in (0, 1, 2, 3, 7, 8, 16, 31, 64):
        physical = logical + 64
        variants = (bytes(physical), bytes([255])*physical, rng.randbytes(physical),
                    bytes((1<<rng.randrange(8)) if not rng.randrange(11) else 0 for _ in range(physical)),
                    bytes(logical) + rng.randbytes(64))
        for data in variants:
            with guarded(data) as span:
                ends = {8*logical, 8*logical+1, 8*logical+8}
                for pos in sorted(set(range(min(27, 8*logical+9))) | ends):
                    for signed in (0, 1):
                        for width in range(32-signed):
                            value, end, actual = word(717), word(718), C.c_int(-1)
                            ref = known(span, 8*logical, pos, width, signed, C.byref(actual))
                            assert rice(span, len(data), pos, 8*logical, width, signed, C.byref(value), C.byref(end))
                            assert (value.value, end.value) == (ref, actual.value), (logical, pos, width, signed, data[:8])
                            counts["rice_value_and_cursor"] += 1
    for n in range(4):
        with guarded(rng.randbytes(n)) as span:
            for width in (0, 10, 31, 32):
                result, end = word(717), word(718)
                assert not rice(span, n, 0, 8*n, width, 0, C.byref(result), C.byref(end))
                assert (result.value, end.value) == (717, 718)
                counts["short_loan"] += 1
    probes = [original.read_bytes()[:2000]]
    for version in (0, 1, 2, 3, 255):
        for typ in (0, 1, 2, 3, 4, 5, 6, 15):
            for channels in (0, 1, 2, 8, 9):
                for block in (0, 1, 256, 65535, 65536):
                    data = b"ajkg" + bytes([version]) + packed(prefix(version, typ, channels, block, 0, 3, None)) + bytes(128)
                    probes.extend((data[:68], data[:69], data[:70], data))
    for _ in range(3000):
        n = rng.randrange(134)
        probes.append((b"ajkg" + bytes([rng.randrange(256)]) + rng.randbytes(n))[:n])
    wire = b"".join(struct.pack(">I", len(data)) + data for data in probes)
    native_scores = subprocess.run([native_probe], input=wire, capture_output=True, check=True).stdout
    for data, (expected,) in zip(probes, struct.iter_unpack(">I", native_scores), strict=True):
        with guarded(data + bytes(64)) as span:
            value = word(717)
            assert score(span, len(data), C.byref(value)) and value.value == expected, data[:16]
            counts["registered_probe"] += 1
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("original", type=Path)
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        results = check(*build(args.stock.resolve(), Path(tmp), args.native.resolve()), args.original)
        print(json.dumps(results))
        if args.report:
            args.report.write_text(json.dumps(results, indent=2) + "\n")
