"""Compare the pinned DefraDB K-means module with its checked Vive slice substitution."""

import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
PIN = "76e33a06a85d4e5108a59f2aac92070df70e51de"
KMEANS = "crates/db/src/index/vector/quantize/kmeans.rs"
CUTOFF_ORIGINAL = """    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    if threads == 1 || slots.len() < PARALLEL_MIN {"""
CUTOFF_FIRST = """    let threads = if slots.len() < PARALLEL_MIN {
        1
    } else {
        std::thread::available_parallelism().map_or(1, |n| n.get())
    };
    if threads == 1 {"""


def output(command, cwd):
    return subprocess.check_output(command, cwd=cwd, text=True).strip()


def replace_helper(source, binding):
    start = source.index("fn for_each_parallel<T: Send>(")
    end = source.index("\n}\n", start) + 2
    return source[:start] + binding + source[end:]


def build(rust_repo, scratch, cargo, target):
    tree = scratch / "defradb"
    tree.mkdir()
    archive = scratch / "defradb.tar"
    subprocess.run(["git", "archive", "-o", archive, PIN], check=True, cwd=rust_repo)
    subprocess.run(["tar", "xf", archive, "-C", tree], check=True)
    archive.unlink()

    package = tree / "crates/defra-core/src/bin/vive_kmeans"
    package.mkdir(parents=True)
    # All modules get the same test-only adapter to reach private assign().
    # The baseline retains every line of the pinned module.
    source = (tree / KMEANS).read_text()
    candidate = replace_helper(source, "use crate::generated::for_each_parallel;")
    start = source.index(CUTOFF_ORIGINAL)
    cutoff_first = source[:start] + CUTOFF_FIRST + source[start + len(CUTOFF_ORIGINAL):]
    for name, body in [("original", source), ("cutoff_first", cutoff_first), ("substituted", candidate)]:
        (package / f"{name}.rs").write_text(body + "\nexpose_to_driver!();\n")
    (package / "main.rs").write_text((HERE / "harness.rs").read_text())
    rendered = output(["lake", "env", "lean", "--run", HERE / "Emit.lean"], CORE)
    (package / "generated.rs").write_text(rendered + "\n")

    subprocess.run([*cargo, "build", "--locked", "--release", "--target-dir", target,
                    "-p", "defra-core", "--bin", "vive_kmeans"], check=True, cwd=tree)
    return tree, target / "release/vive_kmeans", rendered


def test_database(tree, rendered, cargo, target):
    module = tree / KMEANS
    module.write_text(replace_helper(module.read_text(), rendered))
    return output([*cargo, "test", "--locked", "--profile", "super-dev", "--target-dir", target,
                   "-p", "db", "--test", "vector", "quantize_kmeans::"], tree)


def test_upstream_cases(tree, rendered, cargo, target):
    """Run the upstream test module without building the rest of db."""
    package = tree / "crates/defra-core/src/bin/vive_kmeans_cases"
    package.mkdir(parents=True)
    (package / "kmeans.rs").write_text(replace_helper((tree / KMEANS).read_text(), rendered))
    tests = tree / "crates/db/tests/vector"
    shutil.copyfile(tests / "quantize_kmeans.rs", package / "upstream.rs")
    support = (tests / "support/mod.rs").read_text()
    (package / "support.rs").write_text(support[support.index("pub struct Corpus {"):
                                                support.index("/// Seeds are named")])
    # Provide the module path imported by the unchanged tests. Corpus is the
    # only fixture they use; the other support functions depend on the full DB.
    (package / "main.rs").write_text("""#![allow(dead_code)]
extern crate self as db;
mod kmeans;
mod support;
mod upstream;
pub mod index { pub mod vector { pub mod quantize { pub use crate::kmeans::{Clusterer, KMeans}; } } }
""")
    subprocess.run([*cargo, "rustc", "--locked", "--release", "--target-dir", target,
                    "-p", "defra-core", "--bin", "vive_kmeans_cases", "--", "--test"], check=True, cwd=tree)
    return output([target / "release/vive_kmeans_cases", "upstream::"], tree)


def affinities(spec):
    if spec:
        return [set(map(int, spec.split(",")))]
    if hasattr(os, "sched_getaffinity"):
        cpus = sorted(os.sched_getaffinity(0))
        return [set(cpus[:n]) for n in dict.fromkeys((1, min(4, len(cpus))))]
    return [None]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust-repo", type=Path, required=True,
                        help="Git checkout containing the pinned Rust sources")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--bench", action="store_true", help="also time complete assign calls")
    parser.add_argument("--db-tests", action="store_true", help="also run the pinned db crate's upstream K-means tests")
    parser.add_argument("--upstream-cases", action="store_true",
                        help="run the pinned K-means test module and Corpus fixture in isolation")
    parser.add_argument("--cpus", help="Linux CPU IDs, comma separated (default: one CPU, then up to four)")
    parser.add_argument("--cargo-config", action="append", default=[],
                        help="additional Cargo --config key=value or config path")
    args = parser.parse_args()
    cargo = ["cargo"]
    for config in args.cargo_config:
        cargo.extend(["--config", config])
    with tempfile.TemporaryDirectory(prefix="vive-kmeans-") as directory:
        scratch = Path(directory)
        target = Path(os.environ.get("CARGO_TARGET_DIR", scratch / "target")).resolve()
        tree, binary, rendered = build(args.rust_repo.resolve(), scratch, cargo, target)
        runs = []
        for cpus in affinities(args.cpus):
            set_affinity = (lambda: os.sched_setaffinity(0, cpus)) if cpus else None
            raw = subprocess.check_output([binary, *(["--bench"] if args.bench else [])],
                                          preexec_fn=set_affinity, text=True)
            rows = [json.loads(row) for row in raw.splitlines()]
            runs.append(dict(affinity=sorted(cpus) if cpus else None, validation=rows[0], timings=rows[1:]))
        report = dict(rust_revision=PIN, rust_module=KMEANS,
                      vive_revision=output(["git", "rev-parse", "HEAD"], CORE),
                      generated_rust=rendered,
                      rustc=output(["rustc", "-Vv"], tree), cargo=output(["cargo", "-V"], tree),
                      cargo_profile="DefraDB workspace release, --locked",
                      rustflags=os.environ.get("RUSTFLAGS", ""),
                      host=platform.platform(), machine=platform.machine(),
                      rust_cutoff_first_edit=dict(before=CUTOFF_ORIGINAL, after=CUTOFF_FIRST),
                      scope="Complete upstream assign calls in the original, Rust cutoff-first and substituted modules. "
                            "Point and centroid construction is outside timing. Norm allocation, computation, "
                            "worker creation and joining are included. No database IO is timed.",
                      runs=runs)
        if args.upstream_cases:
            report["upstream_module_cases"] = test_upstream_cases(tree, rendered, cargo, target)
            print(report["upstream_module_cases"])
        if args.db_tests:
            report["db_tests"] = test_database(tree, rendered, cargo, target)
            print(report["db_tests"])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    for run in runs:
        print(f"{run['validation']['threads']} available thread(s): "
              f"{run['validation']['assign_cases']} assignment cases passed, {len(run['timings'])} timing samples")


if __name__ == "__main__":
    main()
