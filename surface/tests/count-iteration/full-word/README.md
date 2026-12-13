# Full-word count domains

Use `word(n)` for a nominal count that spans the full unsigned word.
This loop returns at its first index for every positive endpoint,
including 18446744073709551615.

<!-- vive:check -->
```vive
pub domain Count = 0..=18446744073709551615
pub fn first(n:Count):Count
  for i in ..word(n)
    return Count(i)
  return 7
```

Run `python3 -m unittest surface.tests.component.test_full_word_counts`
after building the Surface compiler and native C issuer. The
[typed clients](../typed/high.vive) check all 25 manual outcomes and
byte edits through Reference and C, including partial writes before
refusal. Seven independent latch cases check the arithmetic near
the maximum. They do not traverse the entire range.

## Original qualification

The [contract](CONTRACT.md), [25 manual Source histories](CASES.json),
[Source](source.vive) and [seven separate Core latch cases](LATCH.json) were
frozen at `a77043604` before implementation. The old Source check exits 2/S_TYPE
at the former 32-bit ceiling. The Core arithmetic fixture already admits.
The original 35-case count-refusal packet stays unchanged; the synthetic unit
case beyond the old ceiling now tests beyond unsigned-word transport instead.
The previously accepted 32-bit entry contracts keep their own runtime guards.

The first actual runtime exits 0/report passes: 155 commands, 50 Reference /
100 native Source observations across both routes and GCC O0/O3. These high-bound
cases deliberately return/break or encounter finite checked failures. They test
captured mutable endpoints, continue, zero/singleton, endpoint overflow before
body, partial writes and real narrowing traps. They do not execute 2^64 laps.
Normal tools and all eighteen CLI emissions pass.

The separate Core probe adds seven Reference / fourteen native observations,
including MAX-1→MAX, skipping at MAX and crossing the old 32-bit boundary. It is
not Source iteration coverage. The unchanged quantified
[Bounds.lean](../latch/Bounds.lean) checks with actual exit 0 under Core's pinned
Lean: both `unitLatchBound` and `unitLatchNoWrap` depend on no axioms. Their
arithmetic implication leaves binding isolation, frontend construction and
native translation as separate obligations.

Fourteen focused methods pass normal/optimized Python; 81 units pass normally.
Every emitted Source product receives actual Core admission and independent
Reference/C consumers checking all results, final bytes, canaries and trap
sentinels. All 38 executables retired: 594,528 logical / 622,592 allocated bytes.
No Rust outputs. The producing base is `a27a3d20e` plus captured compiler/test
files, not a clean-commit run. First runtime passes; Source RED remains separate.
[Linux retention](EVIDENCE.md) preserves both original failures and completed
receipts with verified private release restoration. The scratch paths are recorded in the
[original checkpoint](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/PROGRESS.json).

```sh
python3 surface/tests/count-iteration/full-word/runtime.py /tmp/vive-full-count \
  --head "$(git rev-parse HEAD)"
```

Use an unused output directory and stable HEAD/compiler/tools. Paired D149/C160
changes no Core operation/source/ABI/review lock. Raw/provider/allocator/capacity
limits remain separate. No unrolling, termination, native loop theorem,
performance or whole-agent token gain is claimed.

Two independent Darwin clients with `Word` bounds checked interaction with
byte access. At `2^32` and `2^64−1`, a nonempty readonly view returned its first
byte and index zero immediately. A mutable two- or three-byte view wrote each
valid index, then trapped on the next store. The earlier writes remained
visible and the caller's output sentinel survived. Both exact sources had
previously failed admission at the count-domain check. Ten small inputs in
both call modes passed 20 Reference and 40 Apple Clang O0/O3 observations.
[Exact sources, outputs and saved reader](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/full-count-byte-boundaries-20261113.tar.gz)
