# Unsigned clamp expressions at a call

Vive recognizes eight more ways to write a pair of bounded runs, including reversed operands, inclusive comparisons, literal widths, and taking the false edge of a reverse comparison. At 4,096 words the expanded proof reduced whole-export weave time by 6–9%. At 65,536 words the four interquartile ranges include parity. Rust had the lowest median time in all eight cells. Vive finished ahead of C++ in the four larger cells.

The comparison uses compiler `00b020f` and its parent `6122e05`. The measured parent compiler inputs match frozen `f40b2dd`. Both Vive programs allocate and initialize source and destination arrays, weave two runs, consume the result and release both arrays. Rust and C++ perform the same work with zipped ranges. Each arm made two allocations and two frees per timed shape. All four output digests agreed in each block.

| Source | Words | Runs | Parent µs | Candidate µs | Rust µs | C++ µs | Paired candidate/parent [Q1, Q3] |
|---|---:|---|---:|---:|---:|---:|---:|
| Reverse branch | 4,096 | Balanced | 8.858 | 8.468 | 7.050 | 7.392 | 0.941 [0.914, 0.961] |
| Reverse branch | 4,096 | Short left | 8.522 | 7.915 | 6.147 | 6.932 | 0.907 [0.880, 0.946] |
| Reverse branch | 65,536 | Balanced | 349.161 | 347.927 | 324.742 | 391.691 | 0.996 [0.993, 1.008] |
| Reverse branch | 65,536 | Short left | 346.612 | 345.490 | 338.822 | 389.545 | 0.995 [0.984, 1.008] |
| Inclusive branch | 4,096 | Balanced | 8.845 | 8.265 | 7.071 | 7.417 | 0.927 [0.920, 0.960] |
| Inclusive branch | 4,096 | Short left | 8.527 | 7.931 | 6.186 | 6.958 | 0.926 [0.892, 0.959] |
| Inclusive branch | 65,536 | Balanced | 352.121 | 350.870 | 327.112 | 394.494 | 0.995 [0.989, 1.005] |
| Inclusive branch | 65,536 | Short left | 347.909 | 347.157 | 342.329 | 390.479 | 0.997 [0.987, 1.010] |

Times are medians of 24 complete blocks per cell. Each cell uses four balanced method orders six times each. Ratios and inclusive quartiles use the two Vive times within each block. A process ran 128 calls for 4,096 words or 24 calls for 65,536 words. Both cohorts used CPU 68 of an Intel Xeon Platinum 8573C with sibling 69 reserved. [Reverse branch rows](results/forms-inverse.tsv) · [Inclusive branch rows](results/forms-inclusive.tsv) · [Reverse branch allocations](results/forms-inverse-allocations.tsv) · [Inclusive branch allocations](results/forms-inclusive-allocations.tsv) · [Reverse branch environment](results/forms-inverse-environment.json) · [Inclusive branch environment](results/forms-inclusive-environment.json)

## Compiler cost and coverage

The three newly recognized compilation requests took 5–6% longer. Median paired candidate/parent ratios were 1.061 [1.051, 1.075] for the reverse branch, 1.054 [1.026, 1.075] for the inclusive branch, and 1.061 [1.032, 1.084] for literal widths. Search-slice was 1.019 [1.003, 1.034]. The 14 remaining requests had interquartile ranges spanning 1. Each compiler ran in a fresh process, with 12 paired blocks in each order. [864 compiler observations](results/forms-compile.tsv)

All 730 pre-existing compilation requests retained their exit status, standard output and diagnostics, including 220 successes and 510 rejections. Eight of the eleven new sources selected a direct worker. The maximum, wrong branch, and shared-target cases kept the checked call. Parent and candidate each passed 7,337 native calls and 440 interpreter calls against the unsigned endpoint model in each GCC and Clang run. [Compilation comparison](results/forms-corpus.tsv) · [Source generator and model](check_forms.py)

## Reproduce

From `core/` in the `45a2c2f127` checkout containing the workload and its DefraDB inputs, set `PARENT` and `CANDIDATE` to the two compiler binaries and `CPU` to the chosen core. The native environment files record the compiler versions, target and flags.

```sh
dir=$(mktemp -d)
for form in inverse inclusive literals wrong-edge; do
  python3 bench/optimizer/call-bounds/check_forms.py --emit "$form" > "$dir/$form.vive"
done
for form in inverse inclusive; do
  python3 bench/optimizer/call-bounds/measure_weave.py \
    --parent "$PARENT" --candidate "$CANDIDATE" --cpu "$CPU" --source "$dir/$form.vive" \
    --parent-revision 6122e0505642e4ab089dfd261339c7944eabab63 \
    --candidate-revision 00b020f25c5f082119247b8a2cc6aca8ac00fbcc --out "$dir/timed-$form"
done
python3 bench/optimizer/value-ranges/measure_compile.py --parent "$PARENT" --candidate "$CANDIDATE" \
  --cpu "$CPU" --out "$dir/compile.tsv" --ports ../ports/defradb \
  --export inverse "$dir/inverse.vive" run --export inclusive "$dir/inclusive.vive" run \
  --export literal_widths "$dir/literals.vive" run --export wrong_edge "$dir/wrong-edge.vive" run
```
