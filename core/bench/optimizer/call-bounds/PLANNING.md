# Compiling several calls to the same worker

The compiler now solves a callee's bounds once and reuses the result for all eligible call sites and for the worker body. Eight callers of the same weave compiled in 12.47 ms, down from 14.30 ms. With 32 callers the time fell from 40.81 to 32.89 ms. Both programs compiled faster in all 24 paired blocks. Both compilers returned identical status, output and diagnostics on 700 existing requests. Every directed program below produced byte-identical C.

The timings compare compiler `5e43c58` with parent `98b1a4e`. The tested parent Core sources, runtime and standard library match source base `863bfb0`. Each observation is a fresh compiler process pinned to CPU 68. It parses the sources, checks types and ownership, and emits C. Each case ran 24 times per compiler with 12 blocks in each order. Times are medians. Ratios and inclusive quartiles use candidate/parent time within each block.

| Compile request | Parent ms | Candidate ms | Paired ratio [Q1, Q3] | Lower blocks |
|---|---:|---:|---:|---:|
| One shared-worker caller | 6.60 | 6.26 | 0.948 [0.925, 0.983] | 20/24 |
| Eight shared-worker callers | 14.30 | 12.47 | 0.867 [0.860, 0.885] | 24/24 |
| 32 shared-worker callers | 40.81 | 32.89 | 0.819 [0.805, 0.831] | 24/24 |
| Stable sort | 9.99 | 9.36 | 0.951 [0.934, 0.960] | 23/24 |
| Measured owner | 6.64 | 6.24 | 0.941 [0.923, 0.963] | 21/24 |
| Measured span | 6.50 | 6.20 | 0.954 [0.924, 0.976] | 21/24 |
| 32 ordinary procedures | 8.20 | 8.51 | 1.024 [0.998, 1.047] | 7/24 |
| 128 ordinary procedures | 20.57 | 20.94 | 0.997 [0.982, 1.038] | 13/24 |

Fourteen of the 21 interquartile ranges include 1. The DefraDB query cursor and limit ratios were 1.013 and 1.017. The 700-request comparison includes 209 successful exports or compilations and 491 unchanged rejections. It covers 175 Core files, two DefraDB exports and eight explicitly trusted resource exports. [1,008 compiler observations](results/planning.tsv) · [Compilation comparison](results/planning-corpus.tsv) · [Exact command and environment](results/planning-environment.json)

To reproduce from `core/` in the `470ff0e299` checkout containing the workload and its DefraDB inputs, use the owner and span sources emitted by the incoming-storage benchmark and generate the five repeated-call fixtures. Set `PARENT` and `CANDIDATE` to the built executables and `CPU` to an isolated physical core.

```sh
for n in 1 8 32; do
  python3 bench/optimizer/call-bounds/many_callers.py "$n" "/tmp/relay-$n.vive"
done
for n in 32 128; do
  python3 bench/optimizer/call-bounds/many_callers.py --ordinary "$n" "/tmp/ordinary-$n.vive"
done
python3 bench/optimizer/value-ranges/measure_compile.py --parent "$PARENT" --candidate "$CANDIDATE" \
  --ports ../ports/defradb --cpu "$CPU" --out /tmp/vive-planning.tsv \
  --export measured_owner /tmp/vive-incoming-owner/measured.vive run \
  --export measured_span /tmp/vive-incoming-span/measured.vive run \
  --export one_caller /tmp/relay-1.vive run --export eight_callers /tmp/relay-8.vive run \
  --export thirtytwo_callers /tmp/relay-32.vive run --export ordinary32 /tmp/ordinary-32.vive run \
  --export ordinary128 /tmp/ordinary-128.vive run
```

[Incoming source generator](MEASURED.md) · [Repeated-call source generator](many_callers.py)
