# Module-private resident word wrappers

S-LOAN-002 keeps the resident role and producer private while a public scalar
wrapper borrows an incoming view Vector and returns copied words after closure.

## Source pins

| Material | Revision |
| --- | --- |
| Frozen module packet | `3a5a601bfff8b899d777d8b428f19f455185ea01` |
| Resolve/module-fact implementation | `ab91c1fc2ef077799f32610bd92a6e139be7f5b0` |
| Qualification source | `39b9770238f6e556d58ab22d890a58e2cfa10509` |
| Compiler tools | `ab91c1fc2ef077799f32610bd92a6e139be7f5b0` |

## Recorded checks

Finite module scope qualified at the recorded actual gates.

| Gate | Actual exit | Observed scope |
| --- | --- | --- |
| build | 0 | seconds=68.79734621598618 |
| focused | 0 | methods=56; unittest seconds=3.312; seconds=3.3753743919660337 |
| runtime | 0 | seconds=18.634921251039486; commands=44; Reference=32; native=96; maps=4; ELFs=12; reused_histories=8; new_independent_histories=0 |
| ordinary gate | 0 | commands=36; Reference=32; native=64; maps=4; ELFs=8 |
| sanitizers | 0 | commands=8; native=32; ELFs=4 |

## Composition scope

Build and corrected 56 focused methods exit 0. Runtime and supervisor exit 0: 44 commands, 32 Reference and 96 native observations, four maps and 12 ELF hosts. All 36 ordinary O0/O2 commands complete before eight O1 ASan+UBSan compile/run commands. The exact eight original lifetime case objects are reused: zero new independent histories. Module-private resident/producer, retained view helper, later caller mutation and inside-helper/after-caller guard cleanup pass at their own pins. Original S_OPERATION import refusal and the first test-only alpha-renaming fault remain retained. No new Core/ownership/lowerer/ABI or full-suite/performance/size/token/native-theorem claim.

The public copying wrapper retains its incoming view Vector, copies the resident
twice and returns only after the fallthrough Ok arm closes. The owning caller
then checks/changes contents. An inside-helper guard closes resident/adapter
before the caller handles its unchanged parent trap cleanup; an after-arm caller
guard occurs after those loans already ended. Cell and its producer stay private.

All eight original lifetime case objects are reused exactly: zero new independent
contexts. Module/retained-helper call treatments and their actual observations
are new composition evidence, not new lifetime inputs. The [local cohort](../resident-word-loans/QUALIFIED.md)
retains its frozen source, manual cases and producing/runtime pins.

## Authority boundary

Only syntax-qualified private candidates may defer Resolve/duty-import rejection
or be separated from ordinary/pending module resources. That provisional shape
is not admission. Actual catalog registration, exact Source module/finalizer and
call/binder/parent-duty checks remain mandatory. Unregistered raw resources cannot
obtain pending/ordinary owner permissions from the deferral. Public Cell/borrowed
result, private-producer access from importers, copied/passed/escaping resident,
loop/nesting/package/generic and native Cell ABI remain excluded. Existing
ownership/lowerer/Core/drop rules stay unchanged. No global lifetime, foreign-
alias, performance/size/token or native-refinement theorem follows.

## Retained receipts

`.research-cache/evidence/resident-word-modules-linux-20261118-local` retains actual results.

All 12 owned ELF hosts retired, recovering 622592 allocated bytes (589096 logical bytes). No Cargo output was created; retain the active Lean cache for ongoing development.

## Next work

Qualify repeated resident reads within an existing readonly loop, preserving per-iteration closure and all parent custody/backedge rules. Keep live-arm transfers, escaping handles and nested loans separate.
