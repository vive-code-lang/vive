"""Compare scheduled Core loops with scalar prefix-preserving oracles."""
import ctypes as ct
import os
import platform
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
SOURCE = HERE / "kernels.vive"
BYTE = ct.c_uint8
PTR = ct.POINTER(BYTE)
WORD = ct.c_uint64
SIZE = ct.c_size_t


def check_native(out):
    shapes = {
        "transpose_band": [PTR, SIZE, PTR, SIZE, WORD, WORD],
        "fill_columns": [PTR, SIZE, WORD, WORD],
        "pointwise_pair": [PTR, SIZE, WORD],
        "row_pair": [PTR, SIZE, WORD],
        "tag_digest": [PTR, SIZE, WORD, WORD, ct.POINTER(WORD)],
        "borrowed_words": [PTR, SIZE, WORD, WORD],
    }
    pairs = [arg for name in shapes for arg in (name, f"vive_{name}")]
    subprocess.run([CORE / ".lake/build/bin/nativeC", "export-many", SOURCE, out, *pairs], check=True)
    files = [out / f"vive_{name}.c" for name in shapes]
    library = out / ("loops.dylib" if sys.platform == "darwin" else "loops.so")
    subprocess.run([os.environ.get("CC", "cc"), "-O2", "-std=c11", "-fPIC", "-shared",
                    "-pthread", "-I", CORE / "runtime", *files, CORE / "runtime/runtime.c",
                    "-o", library], check=True)
    lib = ct.CDLL(str(library))
    functions = {}
    for name, parameters in shapes.items():
        function = getattr(lib, f"vive_{name}")
        function.argtypes, function.restype = parameters, ct.c_bool
        functions[name] = function
    digest = functions["tag_digest"]
    tags = (BYTE * 12)(1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0)
    code = WORD(91)
    assert not digest(tags, 11, 1, 96, ct.byref(code)) and code.value == 91
    assert digest(tags, 12, 1, 96, ct.byref(code)) and code.value == (17 * 37 + 2) * 37 + 3
    assert digest(tags, 0, 3, 97, ct.byref(code)) and code.value == 17
    source = (BYTE * 320)(*((i * 23 + 1) % 256 for i in range(320)))
    for rows, cols in [(0, 9), (9, 0), (1, 1), (7, 8), (8, 8), (9, 11), (16, 16), (17, 17)]:
        for ns, nd in [(320, 320), (12, 320), (320, 18), (1, 1)]:
            for root in ("transpose_band", "fill_columns"):
                expected = bytearray([77] * 320)
                accepted = True
                for row in range(rows):
                    for col in range(cols):
                        read = row * 16 + col
                        write = col * 16 + row
                        if (root == "transpose_band" and read >= ns) or write >= nd:
                            accepted = False
                            break
                        expected[write] = source[read] if root == "transpose_band" else row & 255
                    if not accepted:
                        break
                dest = (BYTE * 320)(*([77] * 320))
                prefix = (source, ns) if root == "transpose_band" else ()
                got = functions[root](*prefix, dest, nd, rows, cols)
                assert (got, bytes(dest)) == (accepted, expected), (root, rows, cols, ns, nd)
    for root, width in [("pointwise_pair", 1), ("row_pair", 4)]:
        for n, extent in [(0, 0), (1, 1), (11, 11 * width), (64, 64), (64, 19)]:
            data = (BYTE * 80)(*([250] * 80))
            expected = bytearray(data)
            count = n * width
            for i in range(min(count, extent)):
                expected[i] = i & 255
            if count <= extent:
                for i in range(count):
                    x = expected[i]
                    expected[i] = (x & -x).bit_length() - 1 if x else 64
            got = functions[root](data, extent, n)
            assert (got, bytes(data)) == (count <= extent, expected), (root, n, extent)
    for size, n, capacity in [(0, 0, 8), (16, 16, 16), (9, 15, 16), (16, 15, 7)]:
        dest = (BYTE * 16)()
        copied = min(size, n, capacity)
        ok = functions["borrowed_words"](dest, capacity, size, n)
        assert ok == (copied == n)
        assert bytes(dest) == bytes(range(1, copied + 1)) + bytes(16 - copied)
    before = bytes(source)
    assert not functions["transpose_band"](source, 320, source, 320, 8, 8)
    assert bytes(source) == before


def check_words(out):
    template = (HERE / "words.vive").read_text()
    source = bytes((i * 31 + 7) % 256 for i in range(2600))
    for width, layout, observed in [(1, "u8", False), (2, "u16be", False), (4, "u32le", False),
                                    (8, "u64be", False), (8, "u64be", True)]:
        text = template.replace("u64be", layout).replace("mul t row 8", f"mul t row {width}")
        text = text.replace("mul t col 8", f"mul t col {width}")
        if observed:
            text = text.replace("ok = err =", "last?:word ok = last err =")
            text = text.replace("done: return ok", "done: set last value\n  return ok")
        unit = out / "words.vive"
        unit.write_text(text)
        src = out / "words.c"
        with src.open("wb") as stream:
            subprocess.run([CORE / ".lake/build/bin/nativeC", "export", unit, "permute", "vive_permute"],
                           stdout=stream, check=True)
        lib = out / f"words-{width}-{observed}.so"
        arch = ["-march=native"] if platform.machine() == "x86_64" else []
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O3", *arch, "-shared", "-fPIC",
                        "-I", CORE / "runtime", src, "-o", lib], check=True)
        run = ct.CDLL(str(lib)).vive_permute
        run.argtypes = [ct.c_char_p, SIZE, ct.c_void_p, SIZE] + ([ct.POINTER(WORD)] if observed else [])
        run.restype = ct.c_bool
        for ns, nd in [(2600, 2600), (168*14 + 19*width, 2600), (2600, 2 + 136*18 + 15*width)]:
            dest = ct.create_string_buffer(bytes([0xCD]) * 2600, 2600)
            expected = bytearray(dest.raw)
            last = WORD()
            ok = True
            for row in range(19):
                for col in range(15):
                    a, b = 1 + 168*col + width*row, 3 + 136*row + width*col
                    if a+width > ns or b+width > nd:
                        ok = False
                        break
                    expected[b:b+width] = source[a:a+width]
                if not ok:
                    break
            args = [ct.byref(last)] if observed else []
            assert run(source, ns, dest, nd, *args) == ok and dest.raw == expected
            if observed and ok:
                assert last.value == int.from_bytes(source[a:a+width], "big")


def check_rust(out):
    rust = CORE / "tools/rust_host.py"
    subprocess.run([rust, "export-many", "--lib-dir", out, SOURCE, "read_pairs", out / "pairs.rs",
                    SOURCE, "last_column_sample", out / "columns.rs",
                    SOURCE, "read_volume", out / "volume.rs"], check=True)
    driver = out / "driver.rs"
    driver.write_text("""
mod pairs { include!("pairs.rs"); }
mod columns { include!("columns.rs"); }
mod volume { include!("volume.rs"); }
fn main() {
    let a: Vec<u8> = (0..96).map(|i| (i * 17 + 3) as u8).collect();
    let b: Vec<u8> = (0..96).map(|i| (i * 31 + 7) as u8).collect();
    for n in [0, 1, 7, 8, 9, 63, 96, 97] {
        for extent in [0, 12, 95, 96] {
            let expected = a.iter().zip(&b[..extent]).take(n)
                .map(|(x, y)| u64::from(x ^ y)).sum();
            assert_eq!(pairs::evaluate(&a, &b[..extent], n as u64),
                       (n <= extent, expected));
        }
    }
    for (rows, cols) in [(0, 4), (4, 0), (1, 1), (4, 2), (3, 3), (9, 5), (8, 7)] {
        for extent in [0, 16, 79, 96] {
            let mut last = 0;
            let mut ok = true;
            'outer: for row in 0..rows {
                for col in 0..cols {
                    let at = col * 16 + row;
                    if at >= extent { ok = false; break 'outer; }
                    last = u64::from(a[at]);
                }
            }
            assert_eq!(columns::evaluate(&a[..extent], rows as u64, cols as u64), (ok, last));
            let mut sum = 0;
            let mut ok = true;
            'scan: for row in 0..rows {
                for col in 0..cols {
                    sum = 0;
                    for tap in 0..4 {
                        let at = 4 * (col * 16 + row) + tap;
                        if at >= extent { ok = false; break 'scan; }
                        sum = sum * 257 + u64::from(a[at]);
                    }
                }
            }
            assert_eq!(volume::evaluate(&a[..extent], rows as u64, cols as u64), (ok, sum));
        }
    }
}
""")
    binary = out / "pairs"
    subprocess.run([rust, "rustc", "-L", out, "--edition=2021", "-Awarnings", "-O", driver, "-o", binary], check=True)
    subprocess.run([binary], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="vive-affine-") as directory:
        check_native(Path(directory))
        check_words(Path(directory))
        check_rust(Path(directory))
    print("Scheduled C and safe Rust matched scalar outputs, refusal prefixes and alias handling.")
