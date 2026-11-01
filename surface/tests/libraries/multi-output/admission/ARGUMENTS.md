# Argument count, order and snapshot gate

**Frozen internal acceptance contract; prepared-entry replay pending.** This
is one prerequisite of the [normal word admission plan](../ADMISSION.md), not
permission to open the loader. Core and both paired specs remain unchanged.

Cover provider input counts 0–8, 16, 31, 32, 63 and 64, both source tag orders
and both fixed ordinary exits for no-input providers. This gives 30 modules.
Source domains stay within scalar-0: inputs 0–9 and totals 0–20,000. The largest
weighted total is 18,720, so this introduces no full-word arithmetic extension.
Retain the existing source/token/emission budgets; an observer dimension is not
a new language parameter cap.

The Core provider declares inputs in reverse name order, interleaved with
vacant outputs. Its source prototype also reverses parameter names; the caller
passes the corresponding named values. It computes the position-weighted sum
of **all** inputs, preserving first/last values in the success payload. Input
zero selects ordinary `Err`; otherwise it selects `Ok`. The zero-input provider
uses its fixed exit. The error payload is the total plus inactive zero padding.
Each input is changed and consumed after its contribution, making mistaken
actual-slot aliasing observable or rejectable by Core.

Three source consumers return the outcome, ignore it while returning the
caller's first original word (seven without inputs), or supply the same source
word to every provider parameter. Source aliasing must still create independent
private snapshots. Each consumer runs in six storage/call forms. Add a manual
Core wrapper for every module without using Surface emission.

[arguments.json](arguments.json) freezes literals before fixtures/receiver work.
Valid zero/one/nine and ordered-ramp vectors distinguish declaration-order and
name-binding errors. Every input position has a separate invalid-ten case;
the final word also tests the largest transport value. Alias calls have one
host input, regardless of provider arity, and exercise valid/invalid seeds.
Empty calls and native signatures invent no dummy argument.

Require actual Core declaration/wrapper admission, independent Reference and
native O0/O2/fatal ASan/UBSan, exact input/output arity, no publication on traps,
normal CLI refusals and comparisons against separately authored manual Core.
The native observer may generate signatures from dimensions; it must contain
no expected values. Compare selected batch Reference observations with the
established one-file route. Preserve all commands, sources, APIs/maps and actual
observations with source/tool pins and explicit incomplete-run recovery.

Before accepting the gate, freeze and execute Core-admitted input permutation,
omitted-contribution and incorrect-snapshot mutations against unchanged source
literals. Rejected malformed mutations are separate evidence from wrong programs
that Core admits. Do not turn a budget refusal into a runtime pass.

Declaration/visibility neighbors, Fault, provider/edit/grant freshness and paired
normal publication remain later gates. This finite matrix supplies no native
proof, binary-size/speed improvement or whole-agent minimum 2× result.

## Reference runner recovery

The first receiver `e199027f` passed 600 actual admissions / 90 normal CLI refusals
and 4,142 Reference observations, then a 64-subject batch exceeded180 seconds.
Its report remains failed; native execution had not started. No expected answer
changed. The repaired test facade uses the existing public `prepareHostEntry`
once per subject and `HostEntry.runObserved` with fresh frame/regions/policy/fuel
for each case. The original `runHostObserved` is defined by those same calls.
The original one-file route remains a selected compatibility control. Batches
now contain at most 8 subjects, and owned process groups are killed on timeout
with partial diagnostics retained. This is test-harness recovery, not a language
performance claim or a bypass of Core admission. Full replay remains unrun.
