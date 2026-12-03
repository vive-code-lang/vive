# Direct call bounds on owning sort and alternating weave

The caller-proved worker reduced median paired time for mixed stable sort by 3.5% at 4,096 records and 3.8% at 65,536. The sorted 4,096-record case took 2.3% longer. At 65,536 mixed records, Vive took 4.405 ms, Rust took 3.220 ms, and C++ took 4.559 ms.

All measurements compare compiler `73121b0` against its parent `7e19701`. The parent and the independently built `3708a18` have identical Core trees. The process ran on CPU 68 of a Xeon Platinum 8573C with sibling CPU 69 reserved for the run, Clang 18.1.3 and Rust 1.88.0, targeting x86-64-v3. Each native cell contains 24 balanced blocks. Times are median microseconds per complete export. Ratios are the medians of within-block candidate/parent time, with inclusive quartiles. An allocation audit ran separately.

| Complete export | Parent µs | Candidate µs | Rust µs | C++ µs | Paired ratio [Q1, Q3] | Lower blocks |
|---|---:|---:|---:|---:|---:|---:|
| Sort, 4,096 mixed | 207.40 | 199.04 | 171.08 | 233.17 | 0.965 [0.952, 0.978] | 23/24 |
| Sort, 4,096 sorted | 112.25 | 116.01 | 118.92 | 195.60 | 1.023 [1.002, 1.057] | 4/24 |
| Sort, 65,536 mixed | 4,562.89 | 4,404.75 | 3,220.18 | 4,559.04 | 0.962 [0.946, 0.989] | 20/24 |
| Sort, 65,536 sorted | 1,905.64 | 1,902.04 | 1,925.40 | 3,633.77 | 1.010 [0.986, 1.027] | 10/24 |
| Weave, 4,096 balanced | 8.36 | 7.94 | 6.64 | 6.94 | 0.934 [0.910, 0.963] | 21/24 |
| Weave, 4,096 short left | 8.03 | 7.83 | 5.79 | 6.51 | 0.938 [0.924, 1.006] | 17/24 |
| Weave, 65,536 balanced | 332.89 | 336.45 | 310.91 | 376.89 | 0.990 [0.962, 1.036] | 13/24 |
| Weave, 65,536 short left | 323.86 | 322.43 | 318.27 | 371.23 | 0.989 [0.957, 1.023] | 14/24 |

The sort includes construction, stable permutation, digest and release of independently owned payloads. Weave includes two allocations, fill, interleave, digest and release. Both Vive compilers made the same number of allocations and frees in every cell. All four implementations produced the same checked digest in every timed block. The Rust and C++ weaves zip the shared prefix and copy the remaining tail. The Vive source compares how far it has traveled in each run. These are the complete programs being compared. [Sort rows](results/sort.tsv) · [Weave rows](results/weave.tsv) · [Sort allocations](results/sort-allocations.tsv) · [Weave allocations](results/weave-allocations.tsv) · [Rust](weave.rs) · [C++](weave.cpp)

## Fallback, compile and interpreter costs

The generic merge driver calls the ordinary worker with physically short arrays and checks the status and every destination word. At 4,096 elements the paired ratios were 0.999 for valid inputs, 0.953 for a short source, 1.000 for a short destination, 1.002 for short records, and 1.002 for early refusal. The short-record ratio had quartiles [1.0003, 1.0876] and was lower in 5 of 24 blocks. The three-arm rows also include the compiler before word-range specialization, `8de2253`. [Merge rows](results/merge.tsv) · [Merge environment](results/merge-environment.json)

Each compile and reference row is a complete new CLI process. The stable export compiled in 9.41 ms with the parent and 9.80 ms with the candidate, paired ratio 1.038 [1.023, 1.064]. The clamped weave went from 6.09 to 6.51 ms, ratio 1.068 [1.043, 1.085]. The reference interpreter's 4,096-element weave went from 67.63 to 70.25 ms, ratio 1.051 [1.003, 1.095]. These costs apply to parsing, checking and execution or emission together. [672 compile observations](results/compile.tsv) · [336 reference observations](results/reference.tsv)

## Reproduce

From `core/` in the `7b4d127ab9` checkout containing the workload and its DefraDB inputs, use built compilers as `PARENT` and `CANDIDATE`, and an isolated physical core as `CPU`. The whole-sort and weave runners also need `CC`, `CXX` and `RUSTC`.

```sh
python3 bench/optimizer/paired_algorithms.py --workload stable --parent "$PARENT" --candidate "$CANDIDATE" \
  --parent-revision 7e19701 --candidate-revision 73121b0 --cpu "$CPU" --out /tmp/vive-cb-sort
python3 bench/optimizer/call-bounds/measure_weave.py --parent "$PARENT" --candidate "$CANDIDATE" \
  --parent-revision 7e19701 --candidate-revision 73121b0 --cpu "$CPU" --out /tmp/vive-cb-weave
python3 bench/optimizer/value-ranges/measure_merge.py --parent "$PARENT" --candidate "$CANDIDATE" \
  --parent-revision 7e19701 --candidate-revision 73121b0 --pre "$BEFORE_RANGES" --pre-revision 8de2253 \
  --cpu "$CPU" --out /tmp/vive-cb-merge
python3 bench/optimizer/value-ranges/measure_compile.py --parent "$PARENT" --candidate "$CANDIDATE" \
  --ports ../ports/defradb --cpu "$CPU" --out /tmp/vive-cb-compile.tsv
python3 bench/optimizer/call-bounds/measure_reference.py --parent "$PARENT" --candidate "$CANDIDATE" \
  --cpu "$CPU" --out /tmp/vive-cb-reference.tsv
```

[Sort environment and symbol sizes](results/sort-environment.json) · [Weave environment](results/weave-environment.json)
