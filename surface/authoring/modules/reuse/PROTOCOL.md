# Module reuse and retrieval development study

This protocol precedes the comparison sources, execution and token counts. It is
an engineering diagnostic using visible tasks, not held-out agent evidence or an
S3 acceptance result. Keep all outcomes, including a larger Surface program.

## Task and independent behavior

Eight clients expose one word input and an ordinary `Result` represented by tag
and payload. Client k, for k from one through eight, accepts n in 0..7. It returns
`Ok(n + k)` when that sum is at most seven and `Err(0)` otherwise. Any input
outside 0..7 traps and preserves both caller outputs. Zero is an ordinary error
payload, not a trap or absence marker. The oracle uses this mathematical rule
and explicit boundary examples; it must not inspect emitted source.

Compare prefixes containing one, two and eight clients. Every client in every
arm must pass Core admission, Reference and native O0/O2/ASan+UBSan under Clang
and GCC. Surface exercises both existing call strategies. The C observer checks
untouched outputs on traps. Deliberately change one admitted helper result and
require a behavioral mismatch; source admission alone cannot qualify counting.

## Four source arms

- Modular Surface: one shared ordinary domain/helper module and separate clients.
- Flat Surface: independently authored standalone clients without imports.
- Modular Core: one ordinary checked shared helper library and separate clients.
- Flat Core: independently authored standalone clients without library imports.

Use the same sum/refusal contract. Permit direct conditional arithmetic and
constant specialization wherever existing language semantics allow; do not
inflate the Core control with avoidable labels, checks or temporaries. Generated
Core is debugging output, never an authoring denominator. A peer may propose a
stronger Core control: qualify and retain it separately before using its counts.
No hidden prelude, task-specific native primitive or uncounted helper is allowed.
Both flat and modular arms remain visible even if one is dominated.

Count each unique shipped source file once for the one/two/eight-client prefix,
including declarations, imports, comments, checks, helper and error policy. Also
report per-client cold transitive source; do not confuse its repeated total with
unique project source. The common observation driver is test infrastructure,
excluded equally from authoring counts and explicitly listed. Runtime sizes and
compiler performance need their own controlled study.

## Context retrieval diagnostic

For modular Surface, compare exact full-source replies against existing selected
contract, selected body and reachable-body context tools. Serialize the request
and actual response, including relative source names, canonical nominal names,
revision/fingerprint and omission markers. Count required follow-up body replies;
a signature alone does not describe arbitrary helper behavior. Check one/two/eight
requests without an assumed model cache, then report exact unique-source reuse
separately. Do not invent a typed Core context service for the control.

Private implementation changes must change the source revision while preserving
an unchanged public API. A public domain-contract change must change its API and
source revision. These are dependency/tool observations, not new execution claims
for the changed contract. Resource, named-sum and generic modules stay excluded.

## Accounting and decision

Use tiktoken 0.12.0 with cl100k_base and o200k_base. Commit counting code and all
inputs before recording counts; store that counting revision separately from
source/tool execution revisions. Assert unchanged counted sources against their
qualified revisions. Keep rejected or repaired sources in history; never silently
replace a failed qualification with a pass label.

Report every arm/prefix and compare Surface with the strongest qualified Core
source for the same prefix. The minimum ratio is 0.50, but passing this visible
source diagnostic cannot establish the whole-agent gate. Prompts, teaching,
model reasoning, unsuccessful repairs, model cache behavior and task success
remain unmeasured. Use the result to identify whether declaration overhead,
retrieval output or missing reusable operations justify the next development
step. A negative result is a useful outcome, not a reason to weaken the oracle.
