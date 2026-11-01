# Structured-word faults and publication

**Frozen behavior contract; Source/runtime receiver unrun.** This follows the
[declaration gate](DECLARATIONS.md) and remains an internal experiment under
the [normal admission prerequisites](../ADMISSION.md). It changes neither
language, the default loader nor the reviewed Core boundary.

[faults.json](faults.json) contains literal providers, Source clients and 120
independently authored expectations across 16 modules. All providers passed
actual Core admission and declaration queries before any Source probe. Four
dynamic modules combine both alternative orders and separate/shared output
words. Twelve zero-input modules cover success, ordinary refusal, partial-write
Fault, invalid Bool, and empty-alternative refusal/Fault in both orders.

Two Source entries return the result or ignore it and return seven. Ignoring a
result does not erase a call, a selected payload guard or an explicit Fault.
Dynamic cases distinguish faults before writes, after one write and after all
outputs have been initialized. The partial-write case faults in a nested Core
procedure: neither ordinary continuation may resume. Invalid Bool/domain
payloads trap even when unused; invalid entry words trap before calling the
provider. Ordinary refusal reconstructs `Err`, with canonical zero padding.

## Receivers and observable boundaries

Freeze these obligations before implementing the receiver:

1. Requery each actual Core provider. Normal Source `check` and both export
   modes must still refuse without publishing Core/maps.
2. Emit all three storage forms and both call forms for both Source entries;
   re-admit the generated Core. Add separately authored manual Core adapters,
   with the same input/payload guards, as controls.
3. Run the Reference interpreter and retain `inputs`, `ok`, `words` and the
   complete normalized fault message. Match the frozen provider procedure and
   source line exactly. Source guard traps have `fault: null`; explicit Core
   Fault has a diagnostic and no ordinary output words.
4. Execute the emitted C at O0/O2 and fatal ASan/UBSan using a dimension-only
   observer. Sentinel-check every caller output on false. The native boolean
   ABI exposes no fault diagnostic: compare only `inputs`, `ok` and `words`,
   documenting that projection. Never fabricate native diagnostic parity from
   an observer's placeholder `fault: null`.
5. Retain all commands, Source/provider/manual/emitted Core, APIs/maps, observer
   text and observations. Reject incomplete or altered evidence. A failed or
   interrupted run remains incomplete; preserve its original answers and pin.

The planned finite gate has 192 Source artifacts and 32 manual controls,
840 Reference observations and 2,520 native observations. No existing runtime
count qualifies this corpus. Provider/edit/grant freshness, foreign authority,
legacy replay, paired publication and whole-task costs remain separate gates.
No runtime, speed, deployment-size or native-refinement result is claimed here.
