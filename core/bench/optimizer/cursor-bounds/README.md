# Bounds from ordered cursors

In a filter or compaction loop, the read cursor advances on every iteration and the write cursor may advance only on a match. If a read succeeds at `read` and `kept ≤ read`, a store at `kept` in the same owner is in bounds. The ordinary compiler proves this relation on the original checked program. A failed read still takes its original edge with all prior writes intact.

In the first-draft compaction program, `kept ≤ read ≤ n` holds at the loop header. The `read != n` edge gives `read < n`, so `read + 1` cannot wrap. The successful read proves the newly read position exists. A kept word can then advance the write cursor to at most that position. The compiler removes the bounds branch at that store. The two-word input `[2, 7]` still fails at the scan read. The independent odd-value filter reads into a separate work buffer and increments its read cursor before testing the value. Its store uses a bound established before that increment. [Compaction](../holdout/compact.vive) · [Odd-value filter](select-odd.vive)

The compiler selects an unchecked dynamic access, a different index used on the same owner, and a related comparison operand when the budget permits. It tracks strict and weak order between the selected words, small literals and the owner length. Each edge stores at most 32 relations. Intersecting all predecessors retains weak order when one path is strict and another allows equality. Calls, forks and unmodeled effects discard the cursor facts. The existing bounds analysis still supplies any checks it can prove independently. [Selection and whole-pass proof](../../../Vive/Analysis/CursorBounds.lean)

Each distinct instruction effect has a prepared set of transfer rules. The solver reuses those rules when loops are revisited and when it validates the final table. Lean checks that applying each rule preserves the meaning of its facts on a real machine step. The emitter uses a cursor fact only when the checked operand evaluates to a word and the proof supplies a real owner with that word index in bounds. [Transfer rules](../../../Vive/Analysis/CursorTransfer.lean) · [Native access proof](../../../Vive/Model/Optimization/Access.lean)

Reference and native host admission use the same [rewritten graph](../../../Vive/Core/Optimize/Access.lean). A host cannot supply a declared protocol grant. For a procedure without such grants, a [local bounds certificate](../../../Vive/Core/Optimize/Elision/Walk.lean) can rule out the failure edge of a word load or store even when callees are opaque. This can make a channel operation unreachable in the filter or in a [worker called only on failure](../reach-memory/join.vive). A read or copy that can still fail into the same channel prevents export. Native guard selection checks the final worker separately.

The [regression runner](check.py) compares the exported C functions with independent algorithms and raw Core executions. It covers all three channel cases, truncated payloads, padding, wraparound, disagreeing predecessors, a load overwriting its own index, owner replacement, and indices changed by a call or a forked child. See the [failure cases](unsafe.vive).

From `core/`, run the following commands with its Lean toolchain and a CPU available on the host.

```sh
python3 bench/optimizer/cursor-bounds/check.py
python3 bench/optimizer/cursor-bounds/compile.py \
  --compiler "$BASE/nativeC" --compiler "$CAND/nativeC" --cpu "$CPU" --out /tmp/vive-cursor-compile
```

## Native performance

Clean builds of `255fe5f` (parent) and `c9b35e7` (cursor analysis) compiled the unchanged first-draft compaction program. On a Xeon Platinum 8573C, the new compiler reduced full-call time on mixed and long runs at both sizes. The generated entry shrank from 295 to 290 bytes. Timings include the private allocation, copy, compaction, digest and release. All four implementations passed the same 64 untimed ABI checks. [Benchmark harness and controls](../holdout/README.md) · [Toolchains, flags and paired quartiles](results/compact-linux.json) · [576 raw timings](results/compact-linux.tsv)

| Payload words | Runs | Vive µs | Vive / parent | Vive / Rust | Vive / C++ |
| ---: | --- | ---: | ---: | ---: | ---: |
| 4,096 | Unique | 7.58 | 1.005 | 1.228 | 1.026 |
| 4,096 | Mixed | 4.24 | 0.803 | 1.094 | 0.582 |
| 4,096 | Long | 3.27 | 0.843 | 1.585 | 1.034 |
| 131,072 | Unique | 310.63 | 0.983 | 1.112 | 0.980 |
| 131,072 | Mixed | 447.05 | 0.924 | 0.996 | 1.070 |
| 131,072 | Long | 197.87 | 0.915 | 1.171 | 1.046 |

Each ratio is the median over 24 paired trials on CPU 68. Values below one favor Vive. On 131,072 mixed words, Vive finished ahead of Rust in 12 of 24 pairs, with an interquartile range of 0.970–1.046 for the ratio. Rust led on the other five medians. The 4,096-word mixed case was the clearest advantage over C++, with a paired interquartile range of 0.542–0.600.

## Compiler cost

The same two release compilers and an intermediate prototype compiled 13 cases on CPU 88. The prototype implemented the same cursor facts but looked up rule operands in each dataflow iteration. The release prepares those operands once per distinct instruction effect. All 12 trials included all three compilers. Each ran in each position four times. Times below are separate wall-time medians. The final column is the median of each trial's published/parent ratio. [468 raw compiler timings](results/compile.tsv) · [Generator and order](compile.py)

| Program | Parent ms | Prototype ms | Published ms | Published / parent |
| --- | ---: | ---: | ---: | ---: |
| Compaction | 4.47 | 5.62 | 4.96 | 1.084 |
| Odd-value filter | 4.82 | 6.21 | 5.15 | 1.095 |
| 1,024 unrelated operations | 16.31 | 22.40 | 17.66 | 1.065 |
| 32 scatter sites | 6.40 | 10.59 | 7.20 | 1.122 |
| 256 scatter sites | 26.28 | 58.20 | 31.73 | 1.246 |
| 1,024 scatter sites | 147.66 | 272.36 | 168.84 | 1.143 |

The 1,024-site generator loses 1,024 bounds branches. It compiled more slowly than the parent in all 12 paired trials, with an interquartile time ratio of 1.128–1.156. The ordinary walk, tree, vector, prefix and map programs and the three unrelated-operation cases emitted identical C across all three compilers. The DefraDB native limit port also emitted identical C on both releases and passed its action and short-frame cases on both. [DefraDB limit port](https://github.com/vive-code-lang/vive/blob/255fe5f10f3b431854e6451a33992dbd5b6fb3ca/ports/defradb/limit/native.vive)
