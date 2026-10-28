"""Compile checked word-span reads and exercise refusal and recovery in Rust."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
with TemporaryDirectory() as tmp:
    run = Path(tmp)
    sources = {"read_at": HERE / "entries.vive",
               "recover": CORE / "bench/optimizer/entry-spans/frames.vive"}
    for entry, source in sources.items():
        with (run / f"{entry}.rs").open("w") as stream:
            subprocess.run([CORE / ".lake/build/bin/nativeRust", "export", source, entry],
                           stdout=stream, check=True, cwd=CORE)
    main = run / "main.rs"
    main.write_text('''mod read_at;
mod recover;
fn main() {
    let data = [11, u64::MAX, 9, 81, 222];
    let words = &data[1..4];
    assert_eq!(read_at::evaluate(words, 0), Some(u64::MAX));
    assert_eq!(read_at::evaluate(words, 2), Some(81));
    assert_eq!(read_at::evaluate(words, 3), None);
    assert_eq!(read_at::evaluate(words, u64::MAX), None);
    assert_eq!(recover::evaluate(&[]), Some(37));
    assert_eq!(recover::evaluate(&words[..2]), Some(u64::MAX));
    assert_eq!(recover::evaluate(words), Some(89));
}
''')
    subprocess.run(["rustc", "--edition=2021", "-O", main, "-o", run / "test"], check=True)
    subprocess.run([run / "test"], check=True)
