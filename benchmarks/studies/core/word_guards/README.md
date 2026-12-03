# Checked left shift

Does calling the Core library cost more than spelling an exact shift in Surface? The study exports the [Surface operator](../../../../surface/tests/numeric/shifts/candidate.vive) and a [caller of `word_shift_left_exact`](calls.vive) behind the same C function signature. Choose `left` for a runtime shift count or `keep` for a shift by zero with an input domain of 2 through 17.

## Compare the generated workers

From the repository root, build the tools with `./dev build`. Use the system Clang and Clang++ on the path, ahead of the compiler bundled with Lean. Give each run a new output directory.

```sh
work=$(mktemp -d)
./benchmarks/bench study core-exact-shift -- "$work/variable" --entry left
./benchmarks/bench study core-exact-shift -- "$work/constant" --entry keep
```

The [driver](study.py) emits the Surface input to Core before timing. It discards one warm-up pair, then shuffles arm order within each of 31 pairs by default. The printed medians and each directory's `samples.json` describe three different costs.

| Field | What one sample measures |
| --- | --- |
| `exportProcessNs` | Nanoseconds to open the output, launch `nativeC export`, write C and close the file. |
| `clangProcessNs` | Nanoseconds to compile and link that C with `clang -O3 -shared -fPIC`. |
| `callNs` | Nanoseconds per call in a batch of two million calls through the exported function pointer. The batch includes successful shifts and refusals. |

Before collecting a native sample, the [C++ caller](workload.cpp) checks the return status and destination word. A shift succeeds when its count is below 64 and all high bits fit. On refusal the destination retains its sentinel. For `keep`, the caller checks the domain boundaries and the unchanged value of each accepted input.

## Inspect the public failure result

The numeric Surface operator traps on refusal. The [explicit Surface client](explicit.vive) calls the library through a provider and returns a tagged `Reply`. This probe attempts to shift 2 by 63 bits, which overflows the word and yields the error variant.

```sh
./dev probe --surface --core-library core/std/checked_word.vive \
  benchmarks/studies/core/word_guards/explicit.vive safe 2 63
```

In the probe report, both reference and native execution produce `[0, 0]` and `match` is true. The first word is the tag for `Err`. The outer status is `ok` because the client successfully returned that variant.

## Measure range analysis inside the compiler

```sh
./benchmarks/bench study core-exact-shift -- \
  --bounds benchmarks/studies/core/word_guards/calls.vive keep
```

The [Lean observer](Clock.lean) loads and optimizes the procedure before starting its timer. Each sample averages 200 runs of stored-word analysis and comparison queries on that procedure. `normal` uses the compiler's scheduling decision and `forced` runs analysis even when the planner would skip it. Read the nanoseconds per run alongside `proved`, the number of comparison decisions the analysis established. The launcher prints the directory containing the raw samples.
