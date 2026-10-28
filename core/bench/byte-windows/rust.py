"""Exercise caller-relative byte windows, captured word arguments and both return edges."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
with TemporaryDirectory() as tmp:
    build = Path(tmp)
    for name in ("observe", "nested_read"):
        with (build / (name + ".rs")).open("wb") as dest:
            subprocess.run([CORE / ".lake/build/bin/nativeRust", "export", HERE / "borrowed.vive", name],
                           cwd=CORE, stdout=dest, check=True)
    main = build / "main.rs"
    main.write_text("""mod observe;
mod nested_read;
fn main() {
    let data = [3, 8, 13, 21, 34];
    let base = 5 * 256;
    for (s, n, other, width, seen, cursor) in [
        (1, 3, 2, 2, 21, 0), (1, 3, 1, 3, 16, 0), (5, 0, 2, 1, 0, 0),
        (1, 3, 5, 0, 3, 0), (1, 3, 5, 1, 77, 1), (6, 0, 0, 0, 77, 6),
        (u64::MAX, 0, 0, 1, 77, u64::MAX), (1, u64::MAX, 0, 1, 77, 1),
    ] {
        assert_eq!(observe::evaluate(&data, s, n, other, width), Some((base+seen, cursor)));
    }
    for (s, n, offset, seen) in [
        (1, 3, 0, 19), (1, 3, 1, 24), (1, 3, 2, 32), (1, 3, 3, 3),
        (1, 3, u64::MAX, 3), (5, 0, 0, 0), (5, 1, 0, 77), (6, 0, 0, 77),
    ] {
        assert_eq!(nested_read::evaluate(&data, s, n, offset), Some((seen, 5)));
    }
}
""")
    subprocess.run(["rustc", "--edition=2021", "-O", main, "-o", build / "run"], check=True)
    subprocess.run([build / "run"], check=True)
