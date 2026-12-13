# Direct checked host text comparison

In [reads.vive](../reads.vive), `text_run` compares UTF-8 bytes including
embedded NUL. The `text_same` entry evaluates both occurrences of a path.
A Rust getter can return different text each time.
Use the [current replay commands](../README.md) for fixed inputs and native
callback traces.

## Original qualification

The following results and language restrictions describe the compiler and
fixtures at the cited revisions.

S-LIBRARY-009 supports `==`/`!=` between two incoming-root paths ending in
checked host text. One host-record index plus an optional terminal text-element
index is allowed per operand. There is no public Text value, Source string
literal, stored alias or escaping view. Existing scalar paths retain their fences.
Shape selection is pure; each authored index is validated once.

Evaluate left before right and retain its complete typed prefix. A right index
trap/get refusal clears the combined live prefix, excluding vacant destinations.
Both comparison edges choose an internal bit, join and reverse-clear before Bool
publication. Unequal is ordinary successful false, not a trap. UTF-8 compares
exactly, including empty strings/NUL; no normalization or case folding is done.

### Independent inputs and full flow

[Contract](CONTRACT.md) `053acda42`, [Sources](candidate.vive) `922fefd10`,
[manual cases](CASES.json) `1ba9643bd`, [diagnostics](DIAGNOSTICS.md) `a124fd2e6`
and eight-method harness `cd6a243d3` precede production implementation. Fourteen
static rows cover exact equality, empty/NUL/Unicode/non-normalization, prefix
inequality, left/right failures, skipped reads, asymmetric indices and `!=`.
Two native-only cohorts cover changing same-path text and retained-left/right-trap
order. Histories and safe/raw observations remain distinct.

| Gate | Actual finite result |
| --- | --- |
| New Source methods | 8 |
| Affected host methods, normal / optimized Python | 59 /59 |
| Existing Bytes / record methods normal / unit methods | 23 /98 /77 |
| Pre-code handwritten-Core/accessor baseline | 42 Reference;84 static +12 dynamic each safe/raw native |
| Candidate, both lowering strategies | 28 Reference;56 static +8 dynamic each safe/raw native |
| Serial O0/O3 builds | 18 baseline +12 candidate |

Some(0)/raw true+0 is unequal text; None/raw false+inactive0 is a modeled trap.
The two-root/two-word public marshal is reviewed explicitly: host API plus two
pointers and two u64 inputs return status/result `f4` by value. Observer companions
invoke that same public symbol, not a private worker. The handwritten Core uses
disclosed comparison accessors and guarded index adapters; it is not a direct
optimal-cost baseline. Source getter Err evaluates an unused `Nonzero(n-n)` guard
before its false return, preserving the selected trap behavior.

Actual Rust Order/Condition/Index/IndexField storage backs both operands. Alternate
strings remain stable backing; only private selection/trace state changes.
Identical Index paths returning alpha then beta produce successful false with
both complete prefix histories, preventing a purity/identity-fold assumption.
Observed events are authored Host projections; built-in text_at operations and
physical machine loads are not counted. Reference checks logical values and
all input UTF-8 regions, not native callback events.

### Transport correction and retained scope

The first zero-build Reference baseline caught a real byte mismatch hidden by
equal/equal results: default JSON surrogate escapes became `[0,0]` in the pinned
Lean4.19.0 input route. The [standalone probe and review](JSON-TRANSPORT.md) retain
that counterexample under #352. Tapes now use direct UTF-8 (`ensure_ascii=False`)
for the same strings; frozen manual bytes, Source, Core and ABI are unchanged.
The original producer/tape/report remain retained. Empty strings correctly retain
separate empty input regions. No emoji/byte assertion was removed.

The maintained [runtime](runtime.py) and [observer](observer.rs.in) have path-only
portability edits after qualification. Exact producers/templates, first failure,
working bases, generated Core/C/Rust, companions/diffs, tapes/outputs and reports
are retained in the [verified release packet](EVIDENCE-20261112.md). This is finite development
evidence, not fresh clean-source/tool qualification.

All 60 owned native outputs were retired: 113,298,136 summed logical file bytes;
allocated blocks were not measured. No Cargo cache or new Core build was created.
The shared Core Lean cache remains for active consumers. Parser/Core/ABI/source
lock are unchanged. Broader text/traversal, native refinement, performance/size,
full ordering parity and minimum2× whole-agent costs remain open. Repeated Source
paths need not share the callback history of prefetched Core slices.
