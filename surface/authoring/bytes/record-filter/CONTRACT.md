# Bounded byte-record validator/filter

Independent development contract, authored before this client's Source/Core
implementation or execution. All cases and snippets are unrun. Root freezes and
implements Surface; a separate author writes direct Core after this packet is
frozen. Existing helper-window work informs the test design; these are not blind
holdouts. `cases.json` is the literal oracle, not a program-generated answer set.

## Fixed client policy

One standalone module, one incoming read-only `Bytes` root per function, no
resources. Use existing normal callable emission, explicit checked byte provider,
acyclic helpers and named scalar outcomes. The public contracts are:

```vive
pub domain Count=0..4;
pub domain Pos=0..16;
pub domain Byte=0..255;
pub domain Total=0..511;
pub domain Code=0..2;
pub sum Summary { Err(Code), Ok(Count,Total) }
sum Field { Err, Ok(Byte) }
sum Extent { Err, Ok(Pos) }
sum Record { Err(Code), Skip, Take(Byte) }
read_first(view input:Bytes)->Field;
read_size(view input:Bytes)->Extent;
```

These are intended existing spellings, not checked declarations. Root authors
the actual complete Source. `run(view input:Bytes,records:Count)->Summary` first
calls `read_size(input)`. A selected size outside Pos traps; size Err maps to
Err(2). Compute `needed = Pos(records) * 2` with ordinary checked arithmetic.
Unless size equals needed exactly, return Err(0) before any field read. Thus a
well-typed request cannot silently ignore either a truncated frame or a suffix.
Physical lengths above 16 cause the existing selected-size guard to trap before
the length policy; this bounded contract does not promise Err(0) for such inputs.

Capture records in a private scalar limit; initialize index, accepted and total
to zero. The initially admitted form is `while index < limit`. For each index,
form `base = Pos(index) * 2`, then call a Source record helper with
`input[base..base+2]`. That helper calls a field helper with its own
`input[0..1]`; the field helper invokes `read_first` on that one-byte view.

- Tag **0** returns Skip immediately. Never read the value byte. The caller
  increments its index and takes an actual `continue`.
- Tag **1** reads `input[1..2]` through the same field helper and returns Take.
- Any other valid Byte returns Err(1) immediately, without reading its value or
  any later record. A field/provider ordinary Err maps to Err(2).
- For Take, first add `Total(value)` to total, retaining the Total guard, then
  increment accepted. Increment the index once after that arm. A total above
  511 is a Source trap, not a policy error or a partial result.
- After all records, return Ok(accepted,total). No partial count/total is
  published by an Err or trap. Read value zero is ordinary success.

`probe(view input:Bytes,first:Pos,last:Pos)->Summary` is a separately labelled
diagnostic entry: call the same field helper with `input[first..last]`, map its
Err to Err(2), and its Ok(v) to Ok(1,Total(v)). It does not check length or enter
the record loop. This permits a valid empty-view read and a failing dynamic
window to be distinguished without sabotaging the useful client's length check.
The diagnostic is not a second application algorithm or a hidden helper facade.

## Observation contract and causal controls

Summary is the existing **three-word named-outcome** transport: Err(code) is
`[0,code,0]`; Ok(count,total) is `[1,count,total]`. Ordinary errors return true.
False returns publish no words and preserve all three distinct output sentinels
`18446744073709551615`, `18446744073709551614`, `18446744073709551613`.
Input bytes stay unchanged, Reference makes no allocations or owners, and no
resource finalization or FILE/token lifecycle is introduced by this byte client.

The unchanged provider literal is copied in the JSON. Four separately named
test-only provider variants preserve its signatures and unchanged `read_size`:
fault on loaded byte 255, unconditional read refusal, selected word 256, and
unconditional Core Fault. They have no tag/filter/aggregation policy. Their
admission remains unrun. B04's skipped value 255 must never reach the faulting
leaf; this is a causal finite control for the no-value-read requirement.

Every row lists required leaf calls as root-relative origin/extent and ordinary
leaf outcome. These are **manual semantic obligations**, not observed call traces
promised by the old codec. Existing pure-provider observers cannot attest every
call entry/order. Do not turn this field into a self-reported pass: use the B04
causal control, final values and source review, or freeze and qualify a separately
instrumented non-policy provider before claiming direct call-trace coverage.
Plain-provider native traces remain empty.

`helpers/Observe.lean` returns arbitrary output lists, unchanged-memory and
allocation information. `syntax/PositionReference.lean` additionally anchors
actual provider Faults. B16 requires the exact source procedure/line from the
frozen test-provider literal; a Source preflight/payload trap has no provider
Fault anchor. Native Boolean byte transport exposes false/no-publication for
both, and **cannot attest this diagnostic distinction**. B12 is a truncated
call-local-window Source trap with a valid physical root; B13 is an ordinary
empty-read refusal transported as Err(2). Neither is an invalid host call.

The old `syntax/position_observer.c` hardcodes three scalar inputs and supports
only one/two outputs. A maintained typed adapter must support one scalar input
for `run`, two for `probe`, and three outputs for Summary; do not call that file
unchanged reuse. The field helper forwards its incoming view directly, so an
empty diagnostic window reaches the provider ordinary-refusal path. Preserve its left/right guard pages, read-only input mapping,
input comparison and per-output sentinels. This is observer arity work, not a new
Surface/Core ABI. Input/output pointer misuse is a separate native host gate:
nonempty null input, null/misaligned/overlapping output slots and output overlap
with nonempty input must refuse without publication. Valid accessible backing
remains a caller obligation; arbitrary dangling pointers are not promised graceful
refusal. Do not manufacture a Source trap with invalid backing or accept a crash/
timeout as success. Qualify the fault-on-255 leaf's faulting path directly before
using its successful B04 path as a causal witness; that is provider calibration,
not a seventeenth client history.

## Bounded next qualification

Freeze the packet, provider bytes and future Source first. Then check Source/API,
emit both requested callable routes, admit every actual provider/generated Core,
check complete declaration/typed export metadata, and run these exact 16 histories
through actual Reference and native O0/O2/fatal ASan/UBSan. Reference projection
is unnecessary for the pure checked providers. Capture commands, first failures,
raw outputs, input/provider/tool identities and build receipt; retire only owned
binaries after all subprocess consumers exit. Reuse codecs and guarded process/
retirement helpers, not the full historical campaigns. Scope the two probe rows
and four fault-provider controls separately from ordinary application histories.

The direct-Core author must independently implement the same client-owned policy
with factored record/field helpers, exact windows, early exits and guarded sum.
Do not start from generated Surface Core, duplicate bodies, hide policy in the
provider or weaken errors/guards. Current Core supplies VC-005 bytes/windows and
ordinary checked calls; no Core/runtime change is proposed. General static
nominal/refinement parity with Surface remains an explicit risk, not something
these finite programs establish.

Existing `while` is sufficient. Optional `for i in 0..bound` composition with
Bytes is currently refused by `count_iteration.preflight` with S_VIEW. Never use
`1..n`, remove its graph guard wholesale, or gate this useful client on adopting
that feature. No imports, mutable/extra/stored/returned views, Words, resource
mixtures, broader records or new grammar are needed.

Reuse points: S-LIBRARY-003 and S-OUTCOME-004 in `surface/spec/SPEC.md`;
VC-005 in `core/spec/SPEC.md`; `surface/compiler/byte_calls.py`;
`surface/tests/libraries/borrowed-bytes/helpers/{provider.vive,Observe.lean,README.md}`;
`surface/tests/libraries/borrowed-bytes/syntax/{PositionReference.lean,position_observer.c}`.
The existing helper runner records provider/case freeze `77a1a8cae` and fault
freeze `2525ddf73`; those are historical reuse pins, not this client's producing
revision. Root must bind current exact source objects and coherent actual tools.

Preserve S1–S7 obligations and the negative using-count/source-floor findings.
Complete Source, provider, shared Core helpers, teaching/tool/failure and eventual
agent costs all count. No token ratio, smaller deployment, faster compile, native
theorem or broad resource claim follows from this independent packet. Eventual
promotion should use a cohesive `test(surface): ...` Conventional Commit.
