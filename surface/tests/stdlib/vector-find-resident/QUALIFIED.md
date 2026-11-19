# Production std.vector.find over resident words

Existing S-LIBRARY-027 and S-LOAN-003 permission, draft323/contract335. This is a
Source-only implementation and qualification update, not a new language rule.

## Source pins

| Material | Revision |
| --- | --- |
| Frozen resident implementation packet | `71a582e5a202dceea66f508bd048696d9c9b2ea5` |
| Production std.vector | `cce744a887d6f981e4a6688339694d3785a23570` |
| Qualification source | `131101132f5c953763435d73e6ac02c595fc0208` |
| Compiler tools, unchanged | `332a69f5fc876fff083bd2648b4ea3fcf36a8041` |

## Recorded checks

Finite production implementation qualified at the actual recorded gates.

| Gate | Actual exit | Observed scope |
| --- | --- | --- |
| admission | 0 | commands=10; Two Sources plus four real emit/Core mode pairs; no fresh compiler build. |
| focused | 0 | methods=77; unittest seconds=9.195; seconds=9.328451709996443 |
| runtime | 0 | seconds=35.92408383800648; commands=44; Reference=32; native=96; maps=4; ELFs=12; new_independent_histories=0; reused_input_histories=8 |
| ordinary gate | 0 | commands=36; Reference=32; native=64; maps=4; ELFs=8 |
| sanitizers | 0 | commands=8; native=32; ELFs=4 |

## Implementation and exact reuse

Source controls and actual Core modes pass; 77 focused methods exit 0. Runtime/supervisor exit 0: 44 commands, 32 Reference and 96 native observations, four maps and 12 hosts. O0/O2 precedes ASan+UBSan. Eight exact original vector-find cases and caller bytes are reused, zero new histories. Actual production matches the frozen resident candidate. Full public API, selected find/get contracts and get provider mapping are unchanged; a two-owner append client admits actual Core in both modes, without new native append observations. Three historical implementation-byte checks now compare genuine frozen selected APIs/provider plans; original vendors/evidence remain immutable. Compiler/Core tools are reused without a rebuild. No new language permission, Core/lowerer/ABI, full-suite, performance/size/token or native-theorem claim.

Private FindWord/find_word produces one resident word in the while body. The
direct Ok arm explicitly copies it and falls through; equality and Found return
happen after resident/adapter closure. Search/find/get signatures and behavior,
and the get vector_read_word mapping, remain unchanged. Body/cache dependencies
must still track the changed implementation despite unchanged public API.

All eight original vector-find inputs are reused exactly: eight reused, zero new
independent contexts. They keep the literal first/last/duplicate/missing/full-word
key and caller-mutation outcomes. New implementation observations are distinct
from the [original find cohort](../vector-find/QUALIFIED.md) and [resident scans](../../resources/resident-word-loops/QUALIFIED.md);
their source and runtime pins remain intact. Normal checked providers still do
not execute ReadRefused; this update does not manufacture that coverage.

## Why the production loop remains while

Count syntax is separately supported, but a count inside imported std.vector
currently selects whole-graph count restrictions and ownerLimit1. While avoids
constraining existing two-owner clients. Per-function profile scoping remains
future architecture. Source/Core compatibility of those clients, when recorded,
is not automatically a new two-owner native runtime cohort.

No compiler/Core/lowerer/ABI or resident permission changes, public/private loan
exposure, general borrowing, performance/size/token or native theorem follows.
Finite observations do not prove full extent/exhaustion or global lifetime safety.

## Retained receipts

`.research-cache/evidence/vector-find-resident-linux-20261118-local` retains actual results.

All 12 owned ELF hosts retired: 835584 allocated bytes (801376 logical bytes) recovered. No Cargo output was created; retain the active Lean cache for ongoing development.

## Next work

Add explicit public boolean container queries through ordinary Source composition, preserving refusal separately from empty/absent results and keeping existing contracts stable.
