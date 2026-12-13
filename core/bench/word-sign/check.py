"""Check arbitrary word fields and both physical bit-reader callers against an independent signed oracle."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
from random import Random
import subprocess as sp

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "callers.vive"
MASK = 2**64 - 1
BYTES = bytes((0x91, 0xef, 0x47, 0x80, 0x52, 0xda, 0x19, 0x76, 0x08))
WIDTHS = (*range(66), 127, MASK)
PROCS = ("word_sign_extend", "four_bits", "masked_nibble", "original_reader", "shared_reader")


def extend(raw, width):
    if width > 64:
        return 0, 37
    if not width:
        return 1, 0
    modulus = 1 << width
    field = raw % modulus
    signed = field if field < modulus // 2 else field - modulus
    return 1, signed & MASK


def read(length, pos, width):
    available = 8 * length
    if width > 64 or pos + width > available:
        return 0, 37, 41
    source = int.from_bytes(BYTES[:length], "big")
    field = source >> (available - pos - width)
    return 1, pos + width, extend(field, width)[1]


def tape(rows):
    return "".join(" ".join(map(str, r)) + "\n" for r in rows).encode()


def compare(label, argv, expected, **kwargs):
    result = sp.run(argv, check=True, capture_output=True, **kwargs)
    if result.stdout != expected:
        for index, (got, want) in enumerate(zip(result.stdout.splitlines(), expected.splitlines())):
            if got != want:
                raise ValueError(f"{label} case {index} returned {got!r}, expected {want!r}")
        raise ValueError(f"{label} returned the wrong number of rows")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--issuer-core", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--cc", action="append", required=True)
    a = p.parse_args()
    issuer, out = a.issuer_core.resolve(), a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    native = issuer / ".lake/build/bin/nativeC"
    values = set(range(256)) | {v for i in range(65) for v in ((1 << i)-1, 1 << i, (1 << i)+1) if v <= MASK}
    cases = list(product(sorted(values), WIDTHS))
    rng = Random(0x514e)
    cases.extend((rng.getrandbits(64), width) for width in WIDTHS for _ in range(64))
    readers = [(n, pos, w) for n in (0,1,2,7,8,9) for pos in (*range(8*n+3), MASK-1, MASK) for w in WIDTHS]
    words, reads = tape(cases), tape(readers)
    word_gold = tape(extend(*r) for r in cases)
    read_gold = tape(read(*r) for r in readers)
    (out / "words").write_bytes(words)
    (out / "reads").write_bytes(reads)
    exports = [part for name in PROCS for part in (name, "vive_" + name)]
    sp.run([native, "export-many", SOURCE, out, *exports], check=True)
    rust = out / "stock"
    sp.run([os.environ.get("RUSTC", "rustc"), "-O", "-Funsafe-code", HERE / "stock.rs", "-o", rust], check=True)
    compare("stock", [rust], word_gold, input=words)
    for raw, width in product((0, 0x18, 0xf1, MASK), (0, 1, 4, 63, 64, 65, MASK)):
        got = json.loads(sp.check_output([native, "reference", SOURCE, "word_sign_extend", str(raw), str(width)]))
        ok, value = extend(raw, width)
        assert got == dict(status="ok" if ok else "err", result=value if ok else None)
    compare("Reference readers", ["lake", "env", "lean", "--run", HERE / "Reference.lean", SOURCE, out / "reads"],
            read_gold, cwd=issuer, env={**os.environ, "VIVE_LIBRARY_ROOT": str(issuer.parent)})
    sources = [out / ("vive_" + name + ".c") for name in PROCS]
    for cc in a.cc:
        folder = out / Path(cc).name
        folder.mkdir(exist_ok=True)
        objects = []
        for src in sources:
            obj = folder / (src.stem + ".o")
            sp.run([cc, "-O3", "-std=c11", "-I", issuer / "runtime", "-c", src, "-o", obj], check=True)
            (folder / (src.stem + ".asm")).write_bytes(sp.check_output(["objdump", "-drw", "--disassemble=" + src.stem, obj]))
            objects.append(obj)
        sp.run([cc, *objects, HERE / "host.c", "-o", folder / "host"], check=True)
        sp.run([cc, "-O2", "-std=c11", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                "-I", issuer / "runtime", *sources, HERE / "host.c", "-o", folder / "sanitized"], check=True)
        for binary in (folder / "host", folder / "sanitized"):
            compare(str(binary), [binary], word_gold, input=words)
            compare(str(binary) + " reader", [binary, "reader"], read_gold, input=reads)
    print(len(cases), "word cases,", len(readers), "reader cases,", len(a.cc), "optimized and sanitized C compilers, 28 word Reference cases")


if __name__ == "__main__":
    main()
