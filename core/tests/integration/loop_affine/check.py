"""Compare scheduled Core loops with scalar prefix-preserving oracles."""
import ctypes as ct
import os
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


def export(tool, root, *args):
    return subprocess.check_output(
        [CORE / ".lake/build/bin" / tool, "export", SOURCE, root, *args], text=True
    )


def check_native(out):
    shapes = {
        "transpose_band": [PTR, SIZE, PTR, SIZE, WORD, WORD],
        "fill_columns": [PTR, SIZE, WORD, WORD],
        "pointwise_pair": [PTR, SIZE, WORD],
        "row_pair": [PTR, SIZE, WORD],
    }
    files = []
    for name in shapes:
        path = out / f"{name}.c"
        path.write_text(export("nativeC", name, f"vive_{name}"))
        files.append(path)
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
    before = bytes(source)
    assert not functions["transpose_band"](source, 320, source, 320, 8, 8)
    assert bytes(source) == before


def check_rust(out):
    (out / "pairs.rs").write_text(export("nativeRust", "read_pairs"))
    (out / "columns.rs").write_text(export("nativeRust", "last_column_sample"))
    (out / "volume.rs").write_text(export("nativeRust", "read_volume"))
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
    subprocess.run(["rustc", "--edition=2021", "-Awarnings", "-O", driver, "-o", binary], check=True)
    subprocess.run([binary], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="vive-affine-") as directory:
        check_native(Path(directory))
        check_rust(Path(directory))
    print("Scheduled C and safe Rust matched scalar outputs, refusal prefixes and alias handling.")
