# Private factories with owned results

This is the next bounded SF-007/S5 candidate after private one-owner products,
raw-child factories, exact-child conversion and direct private call returns.
The first immediate-match profile is implemented and qualified at `b826f28cc`;
stored owning results qualify separately at `883cf08c7`. Current language admission and evidence remain in
[the owning-wrapper checkpoint](../STATE.md) and the paired specifications.

## Intended result

A private helper can acquire and prepare one ordinary resource,
returning `Result[Bundle,Code]`. Its caller immediately matches the result:

```vive
make(n:Wide,flag:Bool)->Result[Bundle,Code] {
    match acquire(0) {
        Err(code) => { return Err(code); }
        Ok(child) => {
            bundle := Bundle(child,Meta(n),flag);
            return Ok(bundle);
        }
    }
}
```

This fragment illustrates the selected private profile; the
[complete qualified source](../tests/records/owned-wrappers/result-candidate/STATUS.md)
contains its declarations and consumer. Production syntax is not frozen.
An `Ok` return consumes one available named wrapper. An `Err` return transfers no
owner and requires every local duty settled. Error zero remains an ordinary
result, distinct from a trap. The first profile admits only private scalar-input
factories and immediate exhaustive matching. It does not admit stored owning
outcomes, propagation, public owner ABI, nested owners or general sums.

## Representation before admission

Keep the logical `ResultType`, but select a dedicated internal owning-result
plan before any copied-word outcome layout. Generate a private typed Core
variant with an `Ok` product payload and an `Err` word payload. Each Source
outcome fills that carrier on Core success. Core failure remains the modeled
trap path and leaves the result vacant. Do not represent a product as a word or
register it as a raw resource to reuse an unrelated binder.

Core already has typed variant injection/matching controls in
`core/tests/integration/place_values/values.vive`; resolve, slot effects,
Reference and native instruction rendering must admit the actual new witness.
No new Core instruction has been identified. That source review is not a fresh
execution or a general native-refinement result.

The [handwritten Core witness](../tests/records/owned-wrappers/result-candidate/core/QUALIFIED.json)
at `fd3906f33` now passes three Reference and six observations per native carrier
at O0/O2, with one exact leaked-payload refusal. All15 expected statuses and
runner/supervisor exits match. This qualifies the representation prerequisite,
not Surface admission or general native correctness.

The [Source qualification](../tests/records/owned-wrappers/result-candidate/QUALIFIED.json)
passes14Reference/28pointer/28value with136affected Source and a separate60-method
outcome/inference cohort normal/-O. Original cases and the informed Source route
fault stay separate; no allocator refusal is injected.

## Implementation sequence (first profile delivered)

1. Freeze a Core carrier/transfer witness and independent expected outcomes.
   Exercise private product identity, active payload transfer, vacant error
   output and ordinary error-zero transport through actual admission,
   Reference and native execution before selecting Source representation.
2. Add the private factory and immediate-match judgment. Recognize owning
   products in per-arm duties without broadening old external acquisition
   prototypes. Source factory calls need their own checked match plan; they
   must not masquerade as an external `OwnerCall` or `VariantCall`.
3. Add typed result construction, return and immediate caller matching before
   generic outcome word allocation in both emitters. Reuse existing wrapper
   terminals and compatible variant-control code. Preserve exact evaluation
   order, branch custody, output vacancy and compiler budgets.
4. Qualify the normal CLI flow with independent behavior, admitted wrong-route
   controls, unchanged public scalar ABI and focused Source regressions.
   Update both specs, feature ledger and checkpoint. Measure task/token costs
   separately; fewer source lines do not establish the minimum whole-agent gate.

The main seams are `owned_checking.signatures`, `checking.named_type` and
`result_value`, `ownership` producer/arm handling, and the outcome allocation
paths in `lowering`/`shared`. `variant_values` contains useful active-alternative
control flow but currently assumes external provider plans and raw resources.
Factor actual common behavior instead of inventing provider metadata.

## Independent behavior packet

The [unimplemented Source candidate](../tests/records/owned-wrappers/result-candidate/README.md)
retains seven contexts and five static forecasts frozen before implementation.


Freeze success with preserved metadata; explicit pre-acquisition Source refusal
`Err0`; an empty child returned through `Ok` whose consumer later returns `Err0`;
traps before packing, after packing and in the caller's selected `Ok` arm; and
wrong nominal, leaked arm, duplicate transfer and `Err` with an unsettled owner.
Keep an admitted same-API wrong tag/payload route separate from static refusals.

A deliberate Source policy refusal is not injected allocator failure. The actual
acquisition-refusal branch remains unqualified until a declared independent
adapter can force it. Preserve this distinction in the packet and every report.
Reference heap-empty observations are separate from native free counts, exact
logical owner identities and terminal-event traces.

## Later stages

Stored owning results now use a typed noncopyable carrier, active-arm cleanup
and destructive matching, with a [separate qualification](../tests/records/owned-wrappers/result-stored/QUALIFIED.json). Private consuming carrier parameters are
[separately qualified](../tests/records/owned-wrappers/result-consumers/QUALIFIED.json).
Whole-carrier return/forwarding remains a next stage after Source terminal-error
coverage; it must preserve exact per-exit custody. Only the `Ok` arm
owns a wrapper. Public resource transport, generic wrappers, multi-owner graphs,
pending operations and richer resource families need their own stages.

Keep files, locks, transactions, buffers and SSH in the resource coverage plan;
this vector-backed candidate does not implement their adapters. Do not change
snapshot defaults, implicit moves, authored-facts authority or concurrency rules
as a side effect of this work.
