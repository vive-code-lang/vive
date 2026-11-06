# Checked byte-record filter

A bounded development client: validate a fixed-width frame, skip tagged records,
reject unknown tags and aggregate selected values with a checked total. The
[contract](CONTRACT.md) and [sixteen literal histories](cases.json) were frozen
at `369ba76b7` before either implementation or execution. These are informed
development controls, not blind holdouts.

[Surface](program.vive) owns the algorithm, named outcomes and nominal domains.
The [handwritten Core control](manual.vive) was authored independently from the
frozen packet and existing Core examples, without reading Surface or its emitted
Core. It shares field/record helpers, folds the redundant Byte-to-Total widening
check and uses a real skip latch. The provider supplies only byte load/length.
Neither control hides filtering or aggregation in that provider.

The direct Core words retain dynamic guards and do not establish static nominal,
refinement or exact-owner parity. Core false propagates a trap; provider Fault
retains its Reference source anchor. Ordinary Err(0) remains publishing success.
The native Boolean ABI cannot distinguish Fault from a Source trap. Manual leaf
call lists in the JSON are semantic obligations, not observed traces.

## Admission checkpoint

The complete corrected Source passes fourteen actual normal-tool commands at
`b911855af`: Source check, full API, both requested call routes for both entries,
and four generated Core admissions/complete declaration snapshots. Both routes
use existing checked helper frames; they are not independent lowering algorithms.

Two original six-command attempts remain retained: `45a9393d5` used the reserved
helper name `record`; `122ae5375` still constructed `Skip` without parentheses.
Only fixture spellings changed. The compiler and sixteen expected outcomes did
not change. The final fourteen-command suffix reuses the exact already-admitted
provider literals. No runtime result is claimed by this admission checkpoint.

## Remaining qualification

Admit the independently authored Core and bind coherent actual tools. Then run
both Source request routes and handwritten Core through the sixteen histories
using Reference and O0/O2/fatal ASan+UBSan with left/right guarded inputs. Calibrate
the fault-on-255 leaf before counting the successful skipped-value witness.
Qualify the separate typed host observer and pointer-refusal controls. Retain
failed attempts, exact inputs and tool/build receipts. No grammar, default,
Core ABI, token-efficiency or deployment result follows yet.

This uses existing `while`. Optional owner-free counted-loop/Bytes composition
must not delay the client or erase existing refusals. Both language specs remain
compatible: this checkpoint only exercises S-LIBRARY-003, S-OUTCOME-004 and VC-005.

The [typed observer](observer.c) uses `RECORD_SCALARS=1` for run, `2` for probe
and `0` for the raw one-output leaf calibration. Generated C and this observer
must compile in one translation unit so incompatible prototypes fail compilation.
It checks read-only guard-page inputs, false-return output sentinels and unchanged
input bytes. Normal observations contain no synthetic provider traces.

[Thirteen host controls](host-cases.json) run separately against only the values
provider, both Source-inline entries, all three native modes and both placements.
Each process first publishes the independent B03/B13 baseline, then makes one
malformed call. Null inputs/outputs, misaligned outputs, each output alias pair
and input/output overlap must refuse without changing outputs, the writable
misalignment arena or input. Signals/timeouts fail. Accessible backing remains
a caller obligation; arbitrary dangling-pointer recovery is not claimed.
