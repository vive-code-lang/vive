# Checked byte-record filter

A bounded development client: validate a fixed-width frame, skip tagged records,
reject unknown tags and aggregate selected values with a checked total. The
[initial contract](CONTRACT.md) and [sixteen literal histories](cases.json) were frozen
at `369ba76b7` before either implementation or execution. These are informed
development controls, not blind holdouts.

The [typed client](current.vive) passes nested byte windows to imported
readers. Call `run` to filter complete two-byte records or `probe` to
read a selected window. The [count-loop tests](../../../tests/count-iteration/bytes/README.md)
replay all sixteen literal histories using both loop forms.

## Original qualification

The [draft Surface program](program.vive) owns the algorithm, named outcomes and nominal domains.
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
provider literals. No runtime result is claimed by this admission checkpoint. The initial contract
and host packet assumed defensive misalignment refusal; the explicit correction
below supersedes only that outside-ABI assumption.

## Runtime and retained inspection

The independent Core check/complete snapshot passes at `8c5e39726`. The corrected
producer at `7faebd77c` passes 618 commands: 49 Reference observations, 294 native
observations, 120 separate Source-inline host checks and 57 retirements. It runs
both Source request routes and handwritten Core through the sixteen histories
using Reference and O0/O2/fatal ASan+UBSan with left/right guarded inputs. Calibrate
the fault-on-255 leaf before counting the successful skipped-value witness.
The original host assumption and corrected scope are documented below. Retain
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

The original [thirteen-host packet](host-cases.json) is retained unchanged.
The [explicit correction](host-adoption.json) selects ten controls against only
the values provider, both Source-inline entries, all three native modes and both placements.
Each process first publishes the independent B03/B13 baseline, then makes one
malformed call. Null inputs/outputs, each output alias pair and input/output overlap must refuse without changing outputs, the writable
misalignment arena or input. Signals/timeouts fail. Accessible backing remains
a caller obligation; arbitrary dangling-pointer recovery is not claimed.

The first runtime at `e75416cad` stopped after 47 commands on the first
misaligned-output call (observer failure 4). Its prefix has eleven Reference,
26 native and four host observations; it is not a full pass. Core's existing
host ABI requires aligned writable result storage from the caller. Its interval
guards do not establish alignment. The test incorrectly assumed a stronger
contract; no further misaligned `uint64_t` output calls belong in this run.
Defensive alignment guards are a separate unselected Core enhancement.

That attempt also retained four binaries because a new `/proc` map scanner
could not inspect an unrelated nondumpable process. A saved follow-up using the
existing qualified executable/cmdline scanner checked fresh identities and
consumers twice, then retired all four (2,154,496 allocated bytes). The producer
had not serialized its completed ELF identities, so the follow-up does not
claim to reconstruct historical inodes. The corrected producer reuses the
qualified scanner and persists completed output identities before their use.
The original behavior and cleanup failures remain separate, immutable receipts.

The [producer](qualify.py) binds the Root-selected `e4d45d7e` build approval,
exact three actual Core tools and the pinned Lean toolchain. It records commands,
explicit child environment, raw streams, input identities, complete source closure
and typed occupancy metadata, plus final tool bytes. [API metadata](source-api.json)
is a captured guard from the admitted Source, not an independent behavior oracle.
Timeouts and interrupts kill/join the process group with bounded waits, without
an implicit context-exit wait. Success and failure paths
retire only owned outputs after identity/consumer checks, retaining first failure
and cleanup failure separately. Expected cohort: 49 Reference observations,
294 normal native observations, 120 separate host controls and 57 binaries.

To inspect the saved run, restore its files into this study's `results/`
directory. From the repository root, follow the [artifact setup](../../../../docs/artifacts/README.md#restore-evidence)
and run the command below.

```sh
python3 scripts/artifacts.py restore byte-record --from release
```

The [summary](results/summary.json) identifies the producing source and the
Core tools built at `ab2abe195`. Running the producer again requires
the historical build report and matching tools. See the [recorded command](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/authoring/bytes/record-filter/README.md#runtime-and-retained-inspection).

This machine-bound producer requires the retained approved build/tool identities;
a different machine/build needs deliberate review and a separately frozen approval.
It does not rebuild tools or substitute current binaries for historical receipts.

[evidence.py](evidence.py) independently reconstructs the exact finite matrices,
manual values, commands, native mode flags, source/interface association and
persisted retirement identities from saved files through explicit relocation maps.
It executes no compiler/client and offers no execution authentication or new proof.
Release retention and downloaded inspection are recorded separately from the run.

The [qualified summary](results/summary.json) records producing pins, separate
first failures and restore instructions. All 1,610 primary members standard-restore
with exact bytes/modes; the downloaded saved reader passes. Four controlled
corruptions reject wrong results, Boolean/numeric confusion, a wrong Fault site
and falsified sanitizer flags. These are saved-record checks, not client replays.
The complete source screen still misses the minimum: 429 versus 812/814 tokens,
or 487 versus 870/872 with the same provider. No model usage has been measured.
