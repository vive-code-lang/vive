# Ordered-map split representations

These four historical studies build a map with ascending, descending or permuted odd keys, split it at an arbitrary key and consume both results in either order. The word caller checks every key and value. The owning caller also consumes the query and the original payload of every key and value. The checked source, original Rust `BTreeMap::split_off` and independent Clang++ node-handle control share the four-word ABI and complete ordered digest. [Source revisions and imported files](source/sources.json) · [Original processes and markers](history.json.gz)

| Command suffix after `./benchmarks/bench study stdlib-btree-split-` | Original observer | Ordinary input |
| --- | --- | --- |
| `midpoint` | 108 pristine whole, outlined whole and isolated split profiles for the flat, paged and Rust programs | Ascending 4,096-word midpoint |
| `phases` | 60 processes with 180 construction, split and drain parts across flat, paged, intact exterior pages, packed leaves and Rust | Permuted 4,096-owner midpoint with reversed drain |
| `packed` | 264 profiles of packed leaves, exterior search, 16/32/64 capacities and whole-call scaling | 64 permuted word keys |
| `directory` | 120 profiles of ring and three-level directories, midpoint splits and whole-call scaling | 64 permuted word keys |

`--full` executes the original two payloads, three insertion orders and both drain orders at the 4,096 midpoint. The scaling panels additionally use 64, 1,024, 16,384 and 65,536 entries, with forward drain. A Callgrind whole or split mark counts one call to the original public or outlined procedure. In the phase panel, the same executable and PID produce three dumps before the split, after the split and at process termination. Each isolated split agrees with the original inclusive call edge. Both sides of a split are independently checked against the complete ordered sequence.

## Run

```sh
./benchmarks/bench study stdlib-btree-split-midpoint
./benchmarks/bench study stdlib-btree-split-phases -- --full --static
./benchmarks/bench study stdlib-btree-split-packed
./benchmarks/bench study stdlib-btree-split-directory -- --full --custody --check
```

On Linux x86-64, use Lean 4.19, Clang/Clang++ 18, Rust 1.88.0 and Callgrind. A complete build cache can be reused with `--cache DIR`. `--products DIR` runs prepared `historical/before/after` trees. The four supplied-SDK options are `--historical-core`, `--flat-core`, `--before-core` and `--after-core`. A warm ordinary run checks ten real programs and takes 0.78–0.86 seconds on the Xeon. `--full --stages historical --no-controls` limits the marked grid to the original actors. `--regrade` checks the original ordered outputs, split edges and same-PID phase sums without compiling.

The flat representation uses the actual `5a2a3515` library and `df781b61` issuer. The word caller is recovered from its emitted body and the surviving word-drain source at `89f42733`. Its complete pristine and outlined historical executables reproduce byte for byte. The paged, edge, packed, exterior, ring and tiered treatments use the `b793b2c3` issuer and their recorded library revisions. The build restores the exact source closures from public Git and the retained source changes. It resolves the actual checked split worker before applying the original no-inline marker. The scale study's `packed64` label selects the exterior-search source, while the phase study selects the earlier packed leaf source. The Rust controls use the original crate names, panic mode and source paths embedded in assertion metadata.

Both shipping issuers run the historical sources and their own released ordered-map implementation. The latter uses the shipping density threshold and bulk split for large central partitions. The independent Clang++ control transfers existing `std::map` node handles across the lower bound. It has its own recorded marks. [Shipping split source and elapsed comparison](../ordered_intervals/README.md)

## Observations

All **552 original PIDs and 672 physical instruction regions** regrade from the archived Callgrind files. The 36 available original checked/Rust images were reproduced byte for byte and re-executed for 540 original processes. The two intact-exterior-page outlined executables were absent from these four packets. Their twelve original three-part profiles matched the genuine source reissue. All 552 fresh historical results match the original individual regions and included call edges.

The full source-built comparison produced 2,112 independent profiles and 2,496 physical regions, including 648 checked pre/post pairs. All 40 matched checked executable pairs were byte-identical. Across the four panels, both program forms passed 25,080 complete input/result comparisons and 1,663 additional owner success/refusal histories. The twelve original packed-map admission outcomes from the three issuers include a borrowed tree, an unconsumed upper map, a private directory and aliased mutable vectors. [Machine and per-cell qualification](qualification-linux.json) · [Raw observed profiles and full outcomes](measurements-linux.json.gz)

On 4,096 ascending words, the released split alone took 427,622 guest instructions, Rust 8,697 and Clang++ 436,243. The earlier flat checked split took 1,914,548. The paged subtree transfer took 1,234, intact exterior pages 986 and packed leaves 933. The original paged design spent 5,077,972 instructions on construction, versus 1,675,016 for flat, so its complete ascending call was more expensive despite its much smaller split. Packed leaves took 725,610 for construction and 51,575 to drain. For owners, the released midpoint split took 482,080 instructions against Rust's 8,992. Across the three orderings, the released isolated region took 49.2–57.2× Rust for words and 53.6–62.9× Rust for owners. These are guest instruction ratios. The separately registered shipping elapsed study is linked above. [Interior split investigation #247](https://github.com/vive-code-lang/vive/issues/247)

At 65,536 descending word keys, the complete ring and tiered programs used 15.29M and 22.62M instructions, versus Rust's 24.80M and the released library's 57.16M. With the permuted keys the same four counts were 48.64M, 42.91M, 32.79M and 58.60M. The three-level directory does not have one ranking across insertion distributions. [Complete scaling rows](qualification-linux.json)

## Ownership and rollback

`--custody` reapplies the original page instrumentation to the historically issued C, using the matching original allocator header. It checks transfer counters, both result maps, all nested payload identities and the restored source after refusal. The fast mode uses the original nine- and 4,096-resident permuted inputs. `--full --check --custody` runs every original allocation-denial position for the selected representation. `--sanitizer-cc PATH` selects Clang with ASan/UBSan. This observer has its own instrumented program, separate from the Callgrind actor.

The original page ledgers contain 14,172 paged, 13,526 packed-leaf, 13,626 ring and 13,822 tiered histories. Both held and reissued sanitized programs reproduced every original row, including allocator attempt identities and rollback output. On the 4,096 permuted midpoint, paged transferred 38 complete upper pages and reinserted 15 boundary residents. Packed leaves transferred 34 complete upper pages and 47 boundary entries without reinsertion. [Original custody counters and source witnesses](source/custody/history.json.gz)
