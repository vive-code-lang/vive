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

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Frame, check_native, load_frame_image


def check_frames(out, source, frames, flags):
    image = load_frame_image(CORE, os.environ.get("CC", "cc"), out, source, frames, "vive_", flags)
    # Preserve storage beyond a truncated view and check it after the call.
    guard = b"\xcd" * max(len(f.dst) for f in frames)
    check_native(image, "vive_", frames, right=guard, sentinel=91)
    return image


def kernel_frames(source):
    tags = bytes((1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0))
    yield Frame("tag_digest", (), tags[:11], (1, 96), False, tags[:11])
    yield Frame("tag_digest", (), tags, (1, 96), True, tags, (17 * 37 + 2) * 37 + 3)
    yield Frame("tag_digest", (), b"", (3, 97), True, b"", 17)

    for rows, cols in [(0, 9), (9, 0), (1, 1), (7, 8), (8, 8), (9, 11), (16, 16), (17, 17)]:
        for ns, nd in [(320, 320), (12, 320), (320, 18), (1, 1)]:
            for root in ("transpose_band", "fill_columns"):
                dest = bytes([77]) * nd
                expected = bytearray(dest)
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
                reads = (source[:ns],) if root == "transpose_band" else ()
                yield Frame(root, reads, dest, (rows, cols), accepted, bytes(expected))

    for root, width in [("pointwise_pair", 1), ("row_pair", 4)]:
        for n, extent in [(0, 0), (1, 1), (11, 11 * width), (64, 64), (64, 19)]:
            data = bytes([250]) * extent
            expected = bytearray(data)
            count = n * width
            for i in range(min(count, extent)):
                expected[i] = i & 255
            if count <= extent:
                for i in range(count):
                    x = expected[i]
                    expected[i] = (x & -x).bit_length() - 1 if x else 64
            yield Frame(root, (), data, (n,), count <= extent, bytes(expected))

    for size, n, capacity in [(0, 0, 8), (16, 16, 16), (9, 15, 16), (16, 15, 7)]:
        copied = min(size, n, capacity)
        expected = bytes(range(1, copied + 1)) + bytes(capacity - copied)
        yield Frame("borrowed_words", (), bytes(capacity), (size, n), copied == n, expected)


def check_kernels(out):
    source = bytes((i * 23 + 1) % 256 for i in range(320))
    image = check_frames(out, SOURCE, list(kernel_frames(source)), ["-O2", "-pthread"])
    # The host rejects an overlapping destination before the first store.
    both = ct.create_string_buffer(source, len(source))
    assert not image.vive_transpose_band(both, len(source), both, len(source), 8, 8)
    assert both.raw == source


def check_words(out):
    template = (HERE / "words.vive").read_text()
    source = bytes((i * 31 + 7) % 256 for i in range(2600))
    units, frames = [], []
    for width, layout, observed in [(1, "u8", False), (2, "u16be", False), (4, "u32le", False),
                                    (8, "u64be", False), (8, "u64be", True)]:
        text = template.replace("u64be", layout).replace("mul t row 8", f"mul t row {width}")
        text = text.replace("mul t col 8", f"mul t col {width}")
        if observed:
            text = text.replace("ok = err =", "last?:word ok = last err =")
            text = text.replace("done: return ok", "done: set last value\n  return ok")
        name = "permute_last" if observed else f"permute_{layout}"
        units.append(text.replace("proc permute ", f"proc {name} "))
        for ns, nd in [(2600, 2600), (168*14 + 19*width, 2600), (2600, 2 + 136*18 + 15*width)]:
            dest = bytes([0xcd]) * nd
            expected = bytearray(dest)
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
            last = int.from_bytes(source[a:a+width], "big") if observed and ok else None
            frames.append(Frame(name, (source[:ns],), dest, (), ok, bytes(expected), last))
    unit = out / "words.vive"
    unit.write_text("\n".join(units))
    arch = ["-march=native"] if platform.machine() == "x86_64" else []
    check_frames(out, unit, frames, ["-O3", *arch])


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
        check_kernels(Path(directory))
        check_words(Path(directory))
        check_rust(Path(directory))
    print("Scheduled C and safe Rust matched scalar outputs, refusal prefixes and alias handling.")
