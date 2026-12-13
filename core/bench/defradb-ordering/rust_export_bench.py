"""Time Rust-rendered Vive against unchanged and compact Rust controls.

All token preparation is excluded. This isolates lowering and cannot establish
zero-cost direct Rust host-data interop or database performance.
"""
import argparse
import csv
import json
from pathlib import Path
import platform
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
PIN = "76e33a06a85d4e5108a59f2aac92070df70e51de"
SOURCE = "crates/query/src/planner/index_selection/conditions.rs"
MAIN = r"""
fn main() {
    for n in [1,2,4,16,64] {
        for kind in ["forward","reverse","reject-first","reject-last","mixed-direction"] {
            if n==1 && kind=="mixed-direction" { continue; }
            let c=workload(n,kind);
            let schema=Schema::new(&c.index);
            let order=schema.order(&c.order);
            let mut words=vec![order.len() as u64,schema.tokens.len() as u64];
            words.extend(&order); words.extend(&schema.tokens);
            assert_eq!(evaluate(&words),Ok(compact(&order,&schema.tokens)));
            for repeat in 0..7 {
                for j in 0..3 {
                    let method=(j+repeat)%3;
                    let ns=match method {
                        0=>sample(2000000,||code(can_be_ordered_by_index(black_box(&c.order),black_box(&c.index)))),
                        1=>sample(2000000,||compact(black_box(&order),black_box(&schema.tokens))),
                        _=>sample(2000000,||evaluate(black_box(&words)).unwrap_or_else(std::convert::identity)),
                    };
                    println!("{n},{kind},{method},{repeat},{ns}");
                }
            }
        }
    }
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust-repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    source = subprocess.check_output(["git", "show", f"{PIN}:{SOURCE}"],
                                     cwd=args.rust_repo, text=True)
    helper = source[source.index("pub fn can_be_ordered_by_index("):
                    source.index("/// Equality-fixed scalar fields")]
    harness = (HERE / "borrowed_harness.rs").read_text().split("fn main() {")[0]
    harness = harness.replace("__RUST_HELPER__", helper)
    rendered = subprocess.check_output([str(CORE / "tools/rust_host.py"), "export",
                                        str(HERE / "compact.vive"), "ordering_compact"],
                                       cwd=CORE, text=True)
    flags = ["--edition=2021", "-Awarnings", "-Copt-level=3", "-Ccodegen-units=1"]
    with tempfile.TemporaryDirectory(prefix="vive-rust-probe-bench-") as tmp:
        root = Path(tmp)
        program, binary = root / "bench.rs", root / "bench"
        program.write_text(harness + rendered + MAIN)
        subprocess.run([CORE / "tools/rust_host.py", "rustc", *flags, str(program), "-o", str(binary)], check=True)
        raw = subprocess.check_output([str(binary)], text=True)
    names = ["rust-original", "rust-compact", "vive-rust-module"]
    timings = [dict(fields=int(n), kind=kind, method=names[int(method)],
                    repeat=int(repeat), iterations=2000000, elapsed_ns=int(ns))
               for n,kind,method,repeat,ns in csv.reader(raw.splitlines())]
    report = dict(checkout_revision=subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=CORE, text=True).strip(),
                  rust_revision=PIN, rust_function=SOURCE + "::can_be_ordered_by_index",
                  rustc=subprocess.check_output(["rustc", "--version"], text=True).strip(),
                  flags=flags, host=platform.platform(), machine=platform.machine(),
                  scope="Prepared token inputs only; no packing or direct host-data integration is timed.",
                  timings=timings)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(f"wrote {len(timings)} rows to {args.output}")


if __name__ == "__main__":
    main()
