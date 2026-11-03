"""Compare rank-three and dependent-domain loops with independent scalar execution."""
import argparse
import ctypes as ct
from dataclasses import dataclass
import json
import math
import os
from pathlib import Path
import random
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
SOURCE = HERE / "rank.vive"
MASK = (1 << 64) - 1


@dataclass
class Case:
    name: str
    source: bytes | None
    initial: bytes
    words: tuple[int, ...]
    ok: bool
    output: bytes


def transform(src, dst, rows, cols, taps=range(8)):
    out = bytearray(dst)
    for row in range(rows):
        for col in range(cols):
            total = 0
            for k in taps:
                sample, basis = 8 * row + k, 128 + 8 * col + k
                if max(sample, basis) >= len(src):
                    return False, bytes(out)
                total = (total * 257 + src[sample] * src[basis]) & MASK
            pos = 8 * (16 * col + row)
            if pos + 8 > len(out):
                return False, bytes(out)
            out[pos:pos + 8] = total.to_bytes(8, "little")
    return True, bytes(out)


def triangle(src, dst, rows, diagonal):
    out = bytearray(dst)
    for row in range(rows):
        for col in range(row + diagonal):
            read, write = 16 * row + col, 16 * col + row
            if read >= len(src) or write >= len(out):
                return False, bytes(out)
            out[write] = src[read]
    return True, bytes(out)


def neighbors(dst, rows, cols, read_offset, write_offset, interchange=False):
    out = bytearray(dst)
    points = ((r, c) for r in range(rows) for c in range(cols))
    if interchange:
        points = ((r, c) for c in range(cols) for r in range(rows))
    for row, col in points:
        for k in range(2):
            at = 32 * row + 2 * col + k
            read, write = at + read_offset, at + write_offset
            if max(read, write) >= len(out):
                return False, bytes(out)
            out[write] = (out[read] + 17) & 255
    return True, bytes(out)


def signed(word):
    return ((word + (1 << 63)) & MASK) - (1 << 63)


def idct(src, dst, ac, precision):
    """T.81 Q15 separable transform, including the observable workspace."""
    block = [int.from_bytes(src[i:i + 8], "little") for i in range(0, len(src), 8)]
    basis = [[round(32768 * (1 / math.sqrt(2) if k == 0 else 1) *
                    math.cos((2*x + 1)*k*math.pi/16)) for k in range(8)] for x in range(8)]
    def pixel(value):
        return min((1 << precision) - 1, max(0, signed(value + (1 << (precision - 1)))))
    ok = True
    try:
        if ac == 0:
            value = pixel(signed(block[0] + 4) >> 3)
            for i in range(64):
                block[i] = value
        else:
            shift = 32 if precision == 8 else 27
            for row in range(8):
                for x in range(8):
                    total = sum(block[8*row + k] * basis[x][k] for k in range(8)) & MASK
                    if precision != 8:
                        total = (signed(total + 16) >> 5) & MASK
                    block[64 + 8*row + x] = total
            for row in range(8):
                for x in range(8):
                    total = (1 << (shift - 1)) + sum(
                        block[64 + 8*k + x] * basis[row][k] for k in range(8))
                    block[8*row + x] = pixel(signed(total) >> shift)
    except IndexError:
        ok = False
    out = bytearray(dst)
    for i, word in enumerate(block):
        if 8*(i+1) > len(out):
            return False, bytes(out)
        out[8*i:8*i+8] = word.to_bytes(8, "little")
    return ok, bytes(out)


def cases():
    rng = random.Random(0x319)
    src, dst = rng.randbytes(400), rng.randbytes(2400)
    assert transform(src, dst, 3, 4) != transform(src, dst, 3, 4, range(7, -1, -1))
    for rows, cols in [(0, 8), (4, 0), (1, 1), (5, 7), (8, 8), (9, 11), (17, 5)]:
        for ns, nd in [(400, 2400), (129, 2400), (157, 2400), (400, 7), (400, 289)]:
            data, before = src[:ns], dst[:nd]
            yield Case("rank_transform", data, before, (rows, cols),
                       *transform(data, before, rows, cols))
    for diagonal, name in [(0, "triangle_strict"), (1, "triangle_inclusive")]:
        for rows in [0, 1, 2, 7, 8, 9, 16, 19]:
            for ns, nd in [(400, 400), (0, 0), (37, 400), (400, 20)]:
                data, before = src[:ns], dst[:nd]
                yield Case(name, data, before, (rows,), *triangle(data, before, rows, diagonal))
    for name, read, write in [("rank_flow", 2, 32), ("rank_anti", 32, 2)]:
        assert neighbors(dst, 4, 4, read, write) != neighbors(dst, 4, 4, read, write, True)
        for rows, cols in [(0, 8), (8, 0), (2, 3), (7, 8), (9, 11)]:
            for extent in [0, 34, 160, 800]:
                before = dst[:extent]
                yield Case(name, None, before, (rows, cols), *neighbors(before, rows, cols, read, write))
    for ac, precision, words, capacity in [
        (0, 8, 0, 16), (0, 12, 7, 64), (0, 8, 64, 512), (1, 8, 70, 560),
        (1, 8, 127, 1024), (1, 8, 128, 1024), (1, 12, 130, 1048), (1, 12, 128, 301),
    ]:
        data = b"".join((rng.randint(-2000, 2000) & MASK).to_bytes(8, "little") for _ in range(words))
        before = dst[:capacity]
        yield Case("rank_idct", data, before, (ac, precision), *idct(data, before, ac, precision))
    wide = b"".join(rng.getrandbits(64).to_bytes(8, "little") for _ in range(128))
    for precision in [8, 12]:
        before = dst[:1024]
        yield Case("rank_idct", wide, before, (1, precision), *idct(wide, before, 1, precision))


def encoded(data):
    return ",".join(map(str, data)) or "-"


def check_reference(work, rows, core, lake):
    records = work / "cases.txt"
    records.write_text("".join(
        f"{c.name} {encoded(c.source) if c.source is not None else '_'} {encoded(c.initial)} "
        f"{','.join(map(str, c.words))} {int(c.ok)} {encoded(c.output)}\n" for c in rows))
    subprocess.run([lake, "env", "lean", "--run", HERE.parent / "ByteFrames.lean", SOURCE, records],
                   cwd=core, check=True)


def checked_buffer(data):
    raw = b"\x9a" * 3 + data + b"\xe7" * 11
    return (ct.c_ubyte * len(raw)).from_buffer_copy(raw), raw


def check_native(work, rows, binary, core, cc):
    sources = []
    names = sorted({c.name for c in rows})
    for name in names:
        path = work / f"{name}.c"
        with path.open("w") as f:
            subprocess.run([binary / "nativeC", "export", SOURCE, name, f"vive_{name}"],
                           stdout=f, check=True)
        sources.append(path)
    library = work / "rank.so"
    subprocess.run([cc, "-O2", "-std=c11", "-shared", "-fPIC", "-pthread", "-I", core / "runtime",
                    *sources, core / "runtime/runtime.c", "-o", library], check=True)
    lib = ct.CDLL(str(library))
    for c in rows:
        fn = getattr(lib, f"vive_{c.name}")
        view = [ct.c_void_p, ct.c_size_t]
        fn.argtypes = view * (1 if c.source is None else 2) + [ct.c_uint64] * len(c.words)
        fn.restype = ct.c_bool
        dst, original = checked_buffer(c.initial)
        args = []
        if c.source is not None:
            src, frozen = checked_buffer(c.source)
            args.extend([ct.byref(src, 3), len(c.source)])
        got = fn(*args, ct.byref(dst, 3), len(c.initial), *c.words)
        expected = original[:3] + c.output + original[-11:]
        assert (got, bytes(dst)) == (c.ok, expected), (c.name, c.words, len(c.initial))
        if c.source is not None:
            assert bytes(src) == frozen, c.name
    print(f"Generated C matched {len(rows)} complete results, refusal prefixes and canaries.")
    return sources


def schedules(binary, root, source):
    report = json.loads(subprocess.check_output(
        [binary / "vive", "loops", SOURCE, root, "--target", "c", "--json"], text=True))
    return {(offer["rank"], offer["recipe"])
            for profile in report["profiles"] if profile["source"] == source
            for offer in profile["plan"]["offers"]
            if offer["kind"] == "affine" and offer["disposition"] == "selected"}


def check_schedules(binary):
    for root, source, rank, kinds in [
        ("rank_transform", "rank_transform", 3, ("tile", "interchange")),
        ("rank_idct", "jpeg_idct_equation", 3, ("strip-mine", "tile", "interchange")),
        ("triangle_strict", "triangle", 2, ("tile", "interchange")),
        ("triangle_inclusive", "triangle", 2, ("tile", "interchange")),
    ]:
        actual = schedules(binary, root, source)
        assert any(n == rank and k in kinds for n, k in actual), (root, actual)


def llvm_tool(name):
    path = shutil.which(name) or shutil.which(f"{name}-18")
    if path:
        return path
    return subprocess.check_output(["xcrun", "-f", name], text=True).strip()


def check_coverage(work, sources, core, cc):
    driver = work / "exercise.c"
    driver.write_text("""#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_rank_transform(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_rank_idct(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_triangle_strict(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_triangle_inclusive(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
int main(void) {
    uint8_t src[1024], dst[1024] = {0};
    for (size_t i = 0; i < sizeof src; ++i) src[i] = (uint8_t)(17 * i + 13);
    return !(vive_rank_transform(src, 1024, dst, 1024, 8, 8) &&
             vive_rank_idct(src, 1024, dst, 1024, 1, 8) &&
             vive_triangle_strict(src, 1024, dst, 1024, 8) &&
             vive_triangle_inclusive(src, 1024, dst, 1024, 8));
}
""")
    binary, raw, profile = (work / n for n in ("exercise", "exercise.profraw", "exercise.profdata"))
    subprocess.run([cc, "-O2", "-std=c11", "-fprofile-instr-generate", "-fcoverage-mapping",
                    "-pthread", "-I", core / "runtime", driver, *sources, core / "runtime/runtime.c",
                    "-o", binary], check=True)
    subprocess.run([binary], env={**os.environ, "LLVM_PROFILE_FILE": str(raw)}, check=True)
    subprocess.run([llvm_tool("llvm-profdata"), "merge", "-sparse", raw, "-o", profile], check=True)
    for name, assignment, expected in [
        ("rank_transform", " = aff_axis_2;", 512), ("rank_idct", " = aff_axis_2;", 512),
        ("triangle_strict", " = aff_column;", 28), ("triangle_inclusive", " = aff_column;", 36),
    ]:
        listing = subprocess.check_output(
            [llvm_tool("llvm-cov"), "show", binary, f"-instr-profile={profile}", work / f"{name}.c"],
            text=True)
        (work / f"{name}.coverage").write_text(listing)
        # Counts on the coordinate assignment measure visits to scheduled points.
        counts = [line.split("|")[1].strip() for line in listing.splitlines() if assignment in line]
        count = sum(int(n) for n in counts if n.isdecimal())
        assert count >= expected, (name, count, expected)
        print(f"{name} executed {count} scheduled coordinate assignments.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--baseline", action="store_true", help="Check semantics with a pre-schedule compiler")
    parser.add_argument("--coverage", type=Path, help="Save exports and Clang execution counts in this directory")
    args = parser.parse_args()
    binary = args.bin_dir.resolve()
    core = binary.parents[2] if (binary.parents[2] / "lakefile.toml").is_file() else CORE
    with tempfile.TemporaryDirectory(prefix="vive-affine-rank-") as tmp:
        work = args.coverage.resolve() if args.coverage else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        rows = list(cases())
        check_reference(work, rows, core, args.lake)
        sources = check_native(work, rows, binary, core, args.cc)
        if not args.baseline:
            check_schedules(binary)
        if args.coverage:
            check_coverage(work, sources, core, args.cc)


if __name__ == "__main__":
    main()
