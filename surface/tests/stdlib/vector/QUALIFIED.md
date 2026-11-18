# Checked std.vector library

Ordinary Source module; no new compiler profile. Module `3bf317fa2198c9ce73a0871caaf5322913111abd`, runtime `d5ff26096184a23971d28c52995e584bca3e68fa`, unchanged tools `6b77430670fcbb7c0833d8335b5fed51344b7909`.

## Recorded checks

Finite cohort qualified at these gates.

| Gate | Actual exit | Observed scope |
| --- | --- | --- |
| admission | 0 | commands=8 |
| focused | 0 | timeout or interrupt=False; seconds=3.2435149010270834; methods=33; unittest seconds=3.052 |
| runtime | 0 | commands=18; Reference=20; native=40; maps=2; ELFs=4; retired absent=True |
| runtime supervised | 0 | timeout or interrupt=False; seconds=22.18106146302307 |
| retirement | Included in runtime | ELFs=4; allocated bytes=90112; logical bytes=75328; absent=True |

## Operation coverage

All public bindings are checked in the real production module/API. Only init, push, pop, release and split_off receive runtime credit from this application. Reserve/reserve_exact/append/shrink_to/shrink_to_fit are binding-admitted only here; previous append evidence keeps its own pins.

The ten new independent cases cover empty/start/end/middle split, outside/MAX index, suffix allocation refusal, growth, growth refusal and selected raw trap. Twenty Reference and forty native observations are repetitions across call/optimization modes, not new histories. Actual allocator/release/live-block results and asserted trap sentinels do not report finalizer ordering or direct backing-address preservation.

## Limits and next work

Count/Value expose full-word contracts and canonical API decimal-string bounds. MAX is exercised as an index; arbitrary full-word element roundtrips and allocator-size exhaustion remain unqualified. No len/capacity, Source borrow, generic/owned-element or native owner-entry API is added.

The original observer asserts nondecreasing realloc sizes and is unchanged. Its split results do not qualify contraction. The separately frozen [shrink cohort](../vector-shrink/QUALIFIED.md) now covers eight new histories with its own contraction-aware observer, raw-output/resize observations and sanitizer runs. That cohort adds no credit to this original ten-case report; all pins and counts above remain unchanged. Older full and append cohorts remain separate. No compiler/ABI/grant, speed/size/token or native theorem result follows.

## Retained receipts

`.research-cache/evidence/std-vector-linux-20261118-local` retains the actual
admission, focused and Reference/native summaries. Release retention is pending.
All four owned ELF hosts retired, recovering 90112 allocated bytes (75328 logical
bytes). The active Lean cache remains for ongoing work; no Cargo output was created.
