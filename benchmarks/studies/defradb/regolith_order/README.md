# Regolith split-key and constituent comparisons

Regolith orders an internal key by its user bytes, then by its nine-byte sequence and value-type trailer when the user keys tie. Its memtable can compare against a right-hand key whose user bytes and trailer are still separate. The production study calls that exact function in the Regolith crate selected by Rust DefraDB. The 7,755 complete comparisons came from a registered database write, flush, read and reopen. An independent run captured 8,185 byte-slice comparisons, including 434 trailer comparisons. Each tape includes every operand and expected order. [Production crate and dependency selection](../regolith-source.md) · [Original counts](original.json.gz)

| Study | Marked operation | Historical roles |
|---|---|---|
| `defradb-regolith-split-key` | The warmed complete comparator loop in the original crate | Stock Rust and the installed safe Vive-generated comparator |
| `defradb-regolith-constituent-c` | The original checked C export on predecoded byte pairs | Held, experimental small16, selected, Rust and Clang++ |
| `defradb-regolith-constituent-rust` | The original safe Rust slice loop on the same byte tape | Stock Rust, held, tail, small word, small slice, small array and selected |

```sh
./benchmarks/bench study defradb-regolith-split-key --events regrade
./benchmarks/bench study defradb-regolith-constituent-c --events prepare
./benchmarks/bench study defradb-regolith-constituent-c --original --artifacts /tmp/regolith-c
./benchmarks/bench study defradb-regolith-constituent-rust --frozen --artifacts /tmp/regolith-rust
./benchmarks/bench study defradb-regolith-split-key --original --stripped-control --artifacts /tmp/regolith-key
```

The defaults keep the complete captured input and run one pass over representative source treatments. With instruction counting, `--original` runs every original role in both process orders, producing four complete-comparator, ten C-frame and fourteen borrowed-Rust marks. `--frozen` selects the before and after Core emitters on their published byte-order module. The procedure body is identical. The before frontend requires the bare `import storage` header and the after frontend rejects it. Clang++ uses the standard three-way lexicographic algorithm on the same predecoded spans, with separate controls for the complete split key and each constituent comparison. The original Rust test image retains the full production comparator, release LTO, twelve internal-key tests and the registered storage round trip. [Original checked source](https://github.com/vive-code-lang/vive/blob/27a84cabbb4894809509a480cc99010798f79190/core/std/byte_order.vive)

Use Linux, Valgrind, Clang 18, Lean 4.19 and Rust 1.95 for the complete crate and safe Rust receiver. The original C-frame Rust control used Rust 1.97.1. The source builders accept `--regolith-repo`, `--defra-repo`, `--repo`, `--cargo-home`, `--offline`, and explicit compiler paths. `--cache` keeps issued code and linked products for subsequent runs. `--events check` executes the selected programs and grades every returned order. `--artifacts` retains each counter dump, child output and result. [Original production projection](../regolith_source.py)

The optional elapsed comparison reads the monotonic clock around one warmed pass over the same predecoded tape. Every child grades every output after the clock stops. Prepare these carriers with `--frozen --events prepare-clock`, then run `--frozen --events elapsed --blocks 16 --seed 20261102` on an idle physical core. Repeat with seed 20261103. The result stores each child, block order, interval and paired ratio. The original Callgrind products retain their original gates.

For the safe Rust lowering diagnosis, run `defradb-regolith-constituent-rust --guards --original`. It restores the two fallible eight-byte loads or the two fallible scalar loads independently in the after export. The captured operands, output checks, Rust caller and compiler stay fixed. The same `--guards` selection works with `--events prepare-clock` and `--events elapsed`.

The adapter patch includes context from Source Network's Regolith. Its original source is available under Apache 2.0 or MIT. [Apache license](source/LICENSE-APACHE) · [MIT license](source/LICENSE-MIT)

The historical safe Rust tail was built from an intermediate 30-line `Rust.lean` edit on `e08ed9b819`. The checked source and C issuer stay at their recorded revisions. The Rust study reissues that intermediate compiler, then applies the original three manual short-load variants to its output.
