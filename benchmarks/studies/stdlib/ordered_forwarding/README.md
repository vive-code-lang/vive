# Prepared ordered-map projections

Each timed call opens a key or value projection on an existing 240-key map, clones the cursor after 120 commands, executes the rest of a 485-command trace, writes the output and drops the traversal. The same driver checks the complete 3,888-byte frame and both surrounding poison bytes. Building and destroying the tree, reading fixtures and validating output happen outside the timer. [Clock driver](prebuilt-clock.c)

Three selectors run the original historical comparisons.

| Selector | Checked treatment | Controls |
| --- | --- | --- |
| `stdlib-ordered-projection-range` | Shared range endpoints in the Core library | Previous endpoint implementation and Rust `BTreeMap` |
| `stdlib-ordered-projection-forward` | Forward fields across a checked call when the scoped resident and its owner stay live | Previous lowering and Rust `BTreeMap` |
| `stdlib-ordered-projection-cpp` | Both checked treatments | Clang++ with GNU `std::map` |

The public Git base and small retained source changes reproduce all eight original checked C units byte for byte. The Rust and Clang++ implementations each build their own map and traversal. Both original driver/adapter link orders are preserved. [Source revisions](sources.json) [Endpoint change](endpoints.patch) [Checked forwarding change](forwarding.patch)

```sh
export CC=clang-18 CXX=clang++-18 RUSTC="$(rustup which --toolchain 1.88.0 rustc)"
export VIVE_ORDERED_FORWARDING_CACHE=/tmp/vive-ordered-projections
python3 -I -S benchmarks/studies/stdlib/ordered_forwarding/prepare.py --cache "$VIVE_ORDERED_FORWARDING_CACHE"
./benchmarks/bench study stdlib-ordered-projection-forward --input values
./benchmarks/bench study stdlib-ordered-projection-cpp --regrade-only
./benchmarks/bench study stdlib-ordered-projection-range --all --original-order --batch-divisor 4
```

The default runs one projection in four balanced blocks. `--all` adds the second projection, and `--original-order` restores eight blocks and the archived child batch counts. For physical timing, pin a CPU with `--cpu N --sibling M --min-cpu-wall .98 --min-region-cpu-wall .98`. Each admitted pair then satisfies the original whole-child and timed-region CPU thresholds with zero observed busy ticks on the sibling. The regrader reconstructs all 24 published rows from the original process observations. [Original clocks](original.json.gz)

On the Xeon Platinum 8573C, cached commands took 0.16–0.18 s each. Source preparation took 208.5 s of active build time, including a normal incremental retry after Lake failed to write an intermediate file. Repeating the preparation command reuses completed issuer and Lake products. The shared endpoints took 0.77–0.82× their previous implementation. Same-owner field forwarding took 0.45–0.50× its previous lowering, 1.75–2.16× Rust and 1.44–1.65× GNU `std::map` across the two fresh schedules. [Qualification and all 24 ratios](qualification.json) [Issue #149](https://github.com/vive-code-lang/vive/issues/149)
