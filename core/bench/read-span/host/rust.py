"""Compile checked word-span reads and exercise refusal and recovery in Rust."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
with TemporaryDirectory() as tmp:
    run = Path(tmp)
    sources = {"read_at": HERE / "entries.vive",
               "recover": CORE / "bench/optimizer/entry-spans/frames.vive",
               "partial_words": HERE / "calls.vive",
               "observe": CORE / "bench/optimizer/strip-loops/prefix.vive"}
    for entry in ("gather", "mixed_fields", "redirected", "recovered_prefix", "before_short", "guarded_fields", "side_entry", "byte_prefix", "search_then_test", "paired_stride"):
        sources[entry] = HERE / "calls.vive"
    sources["byte_rows_relation"] = CORE / "std/strided_disjoint.vive"
    for entry, source in sources.items():
        with (run / f"{entry}.rs").open("w") as stream:
            subprocess.run([CORE / "tools/rust_host.py", "export", source, entry],
                           stdout=stream, check=True, cwd=CORE)
    main = run / "main.rs"
    main.write_text('''mod read_at;
mod recover;
mod partial_words;
mod observe;
mod gather;
mod mixed_fields;
mod redirected;
mod recovered_prefix;
mod before_short;
mod guarded_fields;
mod side_entry;
mod byte_prefix;
mod search_then_test;
mod paired_stride;
mod byte_rows_relation;
fn main() {
    if std::env::args().nth(1).as_deref() == Some("short-loop") {
        println!("entered");
        println!("{:?}", before_short::evaluate(&[1], 0, 1));
        return;
    }
    assert_eq!(paired_stride::evaluate(0, 64, 512, 768, 48, 47, 999, 777),
               Some((24064, 24640, 0, 15, 24066, 23874)));
    assert_eq!(paired_stride::evaluate(u64::MAX-255, u64::MAX-191, 512, 768, 48, 47, 999, 777),
               Some((23808, u64::MAX-191, 0, 47, 23810, 777)));
    assert_eq!(byte_rows_relation::evaluate(0, 4, 4096, 512, 64, 3, 4096, 768), Some(1));
    assert_eq!(byte_rows_relation::evaluate(0, 4, 4096, 512, 256, 3, 4096, 768), Some(2));
    let input = [11, 17, 192, 8];
    for (start,stop,bound,want) in [
        (1,2,128,(2,17,0)), (1,4,128,(2,192,1)), (3,8,128,(4,8,2)),
        (5,8,128,(5,999,2)), (u64::MAX,2,128,(u64::MAX,999,0)),
    ] {
        assert_eq!(byte_prefix::evaluate(&input,start,stop,bound),Some(want));
    }
    assert_eq!(byte_prefix::evaluate(&[255,17,192],0,3,128),Some((2,192,1)));
    let mut search = [5; 97];
    search[34] = 13;
    assert_eq!(search_then_test::evaluate(&search, 0, 97, 13, 10), Some(34));
    assert_eq!(search_then_test::evaluate(&search, 0, 97, 13, 14), Some(97));
    assert_eq!(search_then_test::evaluate(&search[..34], 0, 97, 13, 10), None);
    let mut delimited = [5;97];
    delimited[34] = 13;
    assert_eq!(byte_prefix::evaluate(&delimited,0,97,128),Some((34,13,3)));
    delimited[34] = 192;
    assert_eq!(byte_prefix::evaluate(&delimited,0,97,128),Some((34,192,1)));
    assert_eq!(before_short::evaluate(&[], 0, 1), None);
    assert_eq!(before_short::evaluate(&[1], 0, 0), None);
    assert_eq!(before_short::evaluate(&[1, 2, 3], 0, 0), Some(3));
    for (mode, complete, declined) in [(0,75,20),(1,77,22),(2,55,25)] {
        assert_eq!(side_entry::evaluate(&[3,8,13],0,3,mode,0),Some(complete));
        assert_eq!(side_entry::evaluate(&[3,8,13],0,3,mode,1),Some(declined));
    }
    assert_eq!(side_entry::evaluate(&[],0,2,1,0),Some(22));
    assert_eq!(side_entry::evaluate(&[3,8],u64::MAX,2,2,0),Some(45));
    let fields: Vec<u8> = (0..14).collect();
    assert_eq!(guarded_fields::evaluate(&fields[..3], 1), Some(0x0102));
    assert_eq!(guarded_fields::evaluate(&fields[..3], 0), None);
    assert_eq!(guarded_fields::evaluate(&fields, 1), Some(0x0102));
    assert_eq!(guarded_fields::evaluate(&fields, 0), Some(0x070605 ^ 0x0a0b0c0d));
    let data = [11, u64::MAX, 9, 81, 222];
    let words = &data[1..4];
    assert_eq!(read_at::evaluate(words, 0), Some(u64::MAX));
    assert_eq!(read_at::evaluate(words, 2), Some(81));
    assert_eq!(read_at::evaluate(words, 3), None);
    assert_eq!(read_at::evaluate(words, u64::MAX), None);
    assert_eq!(recover::evaluate(&[]), Some(37));
    assert_eq!(recover::evaluate(&words[..2]), Some(u64::MAX));
    assert_eq!(recover::evaluate(words), Some(89));
    for (size, expected) in [(0, (0, 37)), (1, (0, u64::MAX)), (2, (0, 9)), (3, (1, 81))] {
        assert_eq!(partial_words::evaluate(&words[..size], 37), Some(expected));
    }
    let (left, right) = ([1, 0, 9, 0], [0, 3, 0, 2]);
    assert_eq!(observe::evaluate(&left, &right[..2], 0, 2, 7), Some((0, 10, 2, 9)));
    assert_eq!(observe::evaluate(&left, &right, 0, 2, 7), Some((1, 28, 4, 9)));
    let input = [3, 8, 13, 21, 34];
    for (n, last) in [(0, 99), (1, 20), (2, 8), (3, 8), (4, 21)] {
        assert_eq!(gather::evaluate(&input[..n], 0, 0), Some(last));
    }
    assert_eq!(gather::evaluate(&input, 1, 0), Some(34));
    assert_eq!(gather::evaluate(&input, 1, 1), Some(25));
    assert_eq!(gather::evaluate(&input, u64::MAX, 0), Some(99));
    assert_eq!(redirected::evaluate(&input, 0, 4), Some(34));
    assert_eq!(redirected::evaluate(&input, 0, u64::MAX), Some(8));
    for (n, last) in [(0, 99), (1, 3), (2, 8), (3, 13)] {
        assert_eq!(recovered_prefix::evaluate(&input[..n], 0), Some(last));
    }
    let bytes = [0x80, 0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef, 0x11];
    assert_eq!(mixed_fields::evaluate(&bytes[..1], 0), Some(99));
    assert_eq!(mixed_fields::evaluate(&bytes[..7], 0), Some(0x8001));
    assert_eq!(mixed_fields::evaluate(&bytes[..8], 0), Some(0xcdab89674523));
    assert_eq!(mixed_fields::evaluate(&bytes, 1), Some(0xcdef11));
}
''')
    subprocess.run([CORE / "tools/rust_host.py", "rustc", "--edition=2021", "-O", main, "-o", run / "test"], check=True)
    subprocess.run([run / "test"], check=True)
    with subprocess.Popen([run / "test", "short-loop"], stdout=subprocess.PIPE, text=True) as child:
        assert child.stdout.readline() == "entered\n"
        try:
            child.wait(timeout=0.25)
        except subprocess.TimeoutExpired:
            child.kill()
        else:
            raise AssertionError("a later short read bypassed an earlier nonreturning call")
