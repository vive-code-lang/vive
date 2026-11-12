# Leading function-scoped host field captures

S-LIBRARY-010 adds a leading declaration prefix such as `view items := store.rows;`.
A checked incoming-root field chain selects an exact host record/slice descriptor
once. Its internal type is distinct from incoming HostType; it is neither a deep
snapshot nor a public/copyable Source value. Existing checked paths can use the
captured handle without re-running its initializer getter.

The initial profile admits only function-leading field chains from incoming
roots. No nested/interleaved declaration, indexed/call/text/word/Bool initializer,
annotation, capture-from-capture, copy/rebind, actual/return/escape or resource mix.
Existing schema and depth/token/slot/line limits remain. Temporary path handles
clear separately from the persistent capture root. Ordinary return evaluates its
result first, then clears this function's captures LIFO. Modeled traps settle its
captures before caller cleanup; normal callee returns retain caller captures.
Loop zero/back/break/continue paths retain outer captures.

## Independent inputs and actual qualification

[Contract](CONTRACT.md) `c843da676`, [Sources](candidate.vive) `523b38521`,
[manual cases/Core control](CASES.json) `66ea846ad`, [diagnostics](DIAGNOSTICS.md)
`30c18eea3` and eight-method harness `f03f34921` precede implementation. Fourteen
static rows cover one/two captures, leaf/index/get/domain failures, record reads,
zero/continue/break loops and caller/callee return/trap separation.

| Gate | Actual finite result |
| --- | --- |
| New Source methods | 8 |
| Affected host methods, normal / optimized Python | 67 /67 |
| Existing Bytes / record methods normal / unit methods | 23 /98 /77 |
| Pre-code Core/static-accessor baseline | 42 Reference;84 static each safe/raw native |
| Pre-code dynamic baseline, Core manual only | 4 each safe/raw native |
| Candidate, both lowerings | 28 Reference;56 static +8 dynamic each safe/raw native |
| Serial O0/O3 builds | 36 baseline +24 candidate |

Source accessor controls qualify stable values/traps only; their actual schedules
are saved but do not implement capture initialization or dynamic semantics. Core
manual and candidate alone compare exact capture traces. LIFO clear is checked in
typed Core/maps/admission, not an invented native disposer callback counter.
Same public root-plus-word by-value f2 entry is used by safe/raw observers.
False has no Source payload; no caller-pointer sentinel claim is added.

Two native-only histories keep original stable backing. Capturing rows A once,
then letting an uncaptured Root getter select B, yields 16 while the capture still
reads A. A changing leaf getter returns 2 then 7 under the same selected descriptor,
yielding 10: capture is not a deep snapshot or cached leaf. Original projected
fields remain unchanged; private selection/trace state resets per safe/raw call.
No callback purity or physical-load assumption is made.

Grouped multi-field and slice.str captures pass Source/both emissions separately;
those two controls add no native claim. Public API/schema closure remains unchanged,
and internal body context is JSON-safe. Parser/new canonical binding grammar are
paired; the tenth grammar example is syntax evidence, not a provider/runtime run.

## Replay and limits

The maintained [runtime](runtime.py) and [observer](observer.rs.in) have only
portable Lake/output paths changed after qualification. Exact producers/templates,
working bases, Core/C/Rust/bindings/companion diffs, tapes and reports are in the
[verified release packet](EVIDENCE-20261112.md). There were no candidate repairs or oracle
changes. This is finite development evidence, not clean-source/tool qualification.

The [saved reader](review_saved.py) independently checks exact unit/row coverage,
manual values, active/inactive return words and capture traces. It preserves the
accessor controls' narrower trace scope. Original reports pass normal/optimized
Python; five corruptions (value, missing row, trace, cohort, inactive word) refuse.
This inspection executes no target and adds no fresh qualification.

All 120 owned native outputs retired 225,603,776 summed logical bytes; allocated
blocks were not measured. No Cargo cache/new Core build; shared Core Lean cache
stays for active consumers. Core instructions/ABI/source-review lock are unchanged.
Indexed/block-local/effectful/text captures, general aliases/traversal/resources,
full Core ordering/error/fullword parity, native refinement, performance/size and
minimum2× whole-agent costs remain separate.
