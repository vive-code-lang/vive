# Logical readonly effects: independent candidate corpus

Status: independent pre-implementation corpus; no target run at freeze.
The original Q11/Q12 questions below now have the separate explicit decision
in [DECISIONS.json](DECISIONS.json): both require edit and must refuse.
The ten R-cases freeze semantic admission/refusal, while Q11/Q12 explicitly
await the write-versus-preservation policy decision. No diagnostic code is
invented or frozen. CASES.json stores complete unsigned64 literals exactly.

Ordinary scalar parameters of logical fn are readonly and retain their entry
values. A raw physical operation or call must honor the same permission as an
expression assignment. An edit parameter permits mutation of its actual
place. A val parameter permits mutation of a callee-local detached copy;
the caller's original word remains unchanged. An explicit Core proc retains
its existing ordinary formal/writeback rules.

A retained formal is not automatically readonly: R05/R06/R07 distinguish
liveness on return from whether its contents changed. Call effects must cover
both ordinary exits. R08 permits an actual passed to a proved nonwriting
callee on either exit; R09 adds repeated readonly actuals under the existing
alias admission rules. Neither grants repeated writable actuals.

Current spelling is grounded in Frame/Operations.operationHead and the
logical caller integration examples: add(dst,left,right) is a raw primitive;
invoke callee(actuals) takes the physical call route. R06/R07 intentionally
use explicit Core procedures so a logical callee's edit annotation alone is
insufficient; the checker must retain real both-exit effects or a complete
nonwriting proof. Raw operation/call spellings cannot silently create local
snapshots to hide a prohibited write to the authored actual.

R03/R04/R10 preserve the caller input while producing a changed local result.
0 becomes1, HIGH becomes HIGH+1, MAX wraps to0; the separately observed original
word retains every high bit, including unsigned MAX. R10's copy=value is a
value copy, not a mutable place alias. No supported scalar mutable-alias
spelling was established during this bounded inspection, so the corpus does
not invent one. If an existing alias construct is identified, add its exact
binding/loan contract before claiming alias-bypass coverage.

Readonly is statically required; refused R-cases have no expected runtime
result. Accepted rows include full word values on OK and ordinary ERR. A
capturing caller must observe each inner status and each declared word;
one-word native roots may use separate scalar accessors. A false public host
return may hide its inner refusal payload, and is not enough by itself.
No packed score, signed narrowing, float conversion or assumed multiword ABI
may replace exact scalar observations.

Decision requested for Q11/Q12: is edit mandatory for any physical write,
including writing the same value or temporarily changing then restoring it,
or can proved final entry-value preservation authorize these two forms?
The expression-assignment path already requires edit syntactically. Keep
these probes pending until the owner/Jeff clarifies how that policy applies
to raw operations. Do not adopt an implicit restoration or effect-erasure
rule from an implementation optimization.

A later receiver must first distinguish syntax failure, semantic effect
refusal, Core admission failure and a genuine accepted run. It must retain
actual statuses and first failures, check exact high-bit/full-u64 results and
all relevant inner exits, and leave explicit Core proc semantics intact.
The snippets select no new arithmetic policy, foreign grant, memory layout,
ownership rule, implicit mode inference, host mutation region or default.

## Implementation boundary

The candidate carries ordinary logical-input positions as required obligations
through source frames and Core admission. The existing scalar readonly checker
must establish each concrete scalar promise, including reached callee effects
on both exits and linked-worker permissions. Requests are never evidence.
Plain Core proc and physical named-frame contracts, val copies, editable inputs,
non-scalar resource rules and the native calling convention stay unchanged.
Generated wrapper argument remaps must preserve scalar obligations; a moved
resident is still checked in its retained original callback. Older compiled
images lacking the mandatory field must be re-admitted or refused. Build,
production-writer and package/runtime qualification remain pending.

## Concrete ordinary generics

The generic resident follow-up found a separate admission gap: the method-only
instance visitor returned no instances for an empty method table. The checker
now visits ordinary concrete roots when abstract logical readonly obligations
need scalar views. Programs without those obligations keep their prior path.
The [generic swap controls](generic-swap/CASES.json) freeze the distinction:
original check admitted the readonly swap, while run already refused it during
entry specialization. That baseline demonstrates an admission discrepancy,
not a wrong executed value. Explicit edit and physical Core controls keep their
existing swap behavior. Corrected build and gate results remain separate.
