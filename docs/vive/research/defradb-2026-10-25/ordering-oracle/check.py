"""Exercise the pinned Rust ordering helper through the proposed symbol projection.

This builds only an extracted, unchanged function with minimal mapper structs.
It does not build DefraDB, call Vive, or benchmark either implementation.
"""

import argparse
import itertools
import json
from pathlib import Path
import subprocess
import tempfile


PIN = "76e33a06a85d4e5108a59f2aac92070df70e51de"
SOURCE = "crates/query/src/planner/index_selection/conditions.rs"

HARNESS = r"""
use std::io::{self, BufRead};
#[derive(PartialEq)]
enum OrderDirection { Asc, Desc }
struct OrderCondition { fields: Vec<String>, direction: OrderDirection }
pub struct OrderBy { conditions: Vec<OrderCondition> }
impl OrderBy { fn is_empty(&self) -> bool { self.conditions.is_empty() } }
struct IndexedField { name: String, descending: bool }
pub struct IndexDescription { fields: Vec<IndexedField> }

__HELPER__

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (order, index) = line.split_once('|').unwrap();
        let conditions = if order.is_empty() { vec![] } else {
            order.split(';').map(|item| {
                let (direction, path) = item.split_once(':').unwrap();
                OrderCondition {
                    fields: if path.is_empty() { vec![] } else {
                        path.split(',').map(|id| format!("field_{id}")).collect()
                    },
                    direction: if direction == "1" { OrderDirection::Desc } else { OrderDirection::Asc },
                }
            }).collect()
        };
        let fields = if index.is_empty() { vec![] } else {
            index.split(';').map(|item| {
                let (direction, id) = item.split_once(':').unwrap();
                IndexedField { name: format!("field_{id}"), descending: direction == "1" }
            }).collect()
        };
        let (usable, reverse) = can_be_ordered_by_index(
            &OrderBy { conditions }, &IndexDescription { fields });
        println!("{},{}", u8::from(usable), u8::from(reverse));
    }
}
"""


def expected(order, index):
    """A nonempty exact prefix whose relative orientation is uniform."""
    if not order or len(order) > len(index):
        return False, False
    if any(path != (name,) for (path, _), (name, _) in zip(order, index)):
        return False, False
    orientations = {a != b for (_, a), (_, b) in zip(order, index)}
    return (True, orientations.pop()) if len(orientations) == 1 else (False, False)


def projected(order, index):
    """One shared, exact-name interner; zero is a valid symbol, not absence."""
    names = dict.fromkeys([name for path, _ in order for name in path] +
                          [name for name, _ in index])
    symbols = {name: i for i, name in enumerate(names)}
    left = ";".join(f"{int(desc)}:" + ",".join(str(symbols[n]) for n in path)
                    for path, desc in order)
    right = ";".join(f"{int(desc)}:{symbols[name]}" for name, desc in index)
    return left + "|" + right


def cases():
    # Semantically distinct spellings remain distinct; dots are not separators.
    for a, b in [("", "a"), ("a.b", "a"), ("A", "a"), ("é", "e\u0301")]:
        yield (((a,), False),), ((a, False),)
        yield (((a,), False),), ((b, False),)
        yield (((a, b), False),), ((a, False), (b, False))
    paths = [()] + [(n,) for n in ("a", "b")] + list(itertools.product(("a", "b"), repeat=2))
    terms = list(itertools.product(paths, (False, True)))
    indexes = [items for n in range(4)
               for items in itertools.product(itertools.product(("a", "b"), (False, True)), repeat=n)]
    for n in range(4):
        for order in itertools.product(terms, repeat=n):
            for index in indexes:
                yield order, index
    # Lengths beyond the exhaustive bound, including a long ignored suffix.
    for n in (4, 11, 12, 64):
        index = tuple((str(i), bool(i % 2)) for i in range(n))
        order = tuple(((name,), direction) for name, direction in index)
        yield order, index
        yield tuple((path, not direction) for path, direction in order), index
        yield order[:1], index


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    root = Path(__file__).resolve().parents[5]
    parser.add_argument("--rust-repo", type=Path, default=root / ".research-cache/defradb-rust-20261025")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--result", type=Path)
    parser.add_argument("--cases", type=Path, help="Optional JSONL corpus for a candidate implementation")
    args = parser.parse_args()
    source = subprocess.check_output(["git", "show", f"{PIN}:{SOURCE}"], cwd=args.rust_repo, text=True)
    helper = source[source.index("pub fn can_be_ordered_by_index("):source.index("/// Equality-fixed scalar fields")]
    corpus = list(cases())
    wire = "\n".join(projected(*case) for case in corpus) + "\n"
    with tempfile.TemporaryDirectory(prefix="vive-order-oracle-") as tmp:
        rust = Path(tmp) / "oracle.rs"
        exe = Path(tmp) / "oracle"
        rust.write_text(HARNESS.replace("__HELPER__", helper))
        subprocess.run([args.rustc, "--edition=2021", "-O", str(rust), "-o", str(exe)],
                       cwd=args.rust_repo, check=True)
        observed = subprocess.check_output([str(exe)], input=wire, text=True).splitlines()
    assert len(observed) == len(corpus), (len(observed), len(corpus))
    counts = {"rejected": 0, "forward": 0, "reverse": 0}
    output = args.cases.open("w") if args.cases else None
    try:
        for i, (case, raw) in enumerate(zip(corpus, observed)):
            want = expected(*case)
            got = tuple(bool(int(bit)) for bit in raw.split(","))
            assert got == want, {"case": i, "order": case[0], "index": case[1], "expected": want, "actual": got}
            counts["reverse" if got[1] else "forward" if got[0] else "rejected"] += 1
            if output:
                output.write(json.dumps({"id": i, "order": case[0], "index": case[1],
                                         "wire": projected(*case), "expected": want}, ensure_ascii=False) + "\n")
    finally:
        if output:
            output.close()
    report = {"rust_revision": PIN, "source": SOURCE, "function": "can_be_ordered_by_index",
              "rustc": subprocess.check_output([args.rustc, "--version"], cwd=args.rust_repo, text=True).strip(),
              "cases": len(corpus), "outcomes": counts,
              "scope": "unchanged extracted Rust helper, minimal structs, shared exact-name symbol projection; no Vive or full DB run"}
    if args.result:
        args.result.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
