# Resident word reads in an outer readonly while body

S-LOAN-003 permits repeated direct registered matches under one exact retained
explicit-view parent. Every resident closes inside its arm before the backedge.

## Source pins

| Material | Revision |
| --- | --- |
| Frozen new scan packet | `6f85b1873b70a283321820d9649869179ccc3511` |
| Ownership admission implementation | `4a18fcd4aeaec697acbc561fb47b5d53606cc412` |
| Qualification source | `604cf59abae02a5abf49fd8c23a865171ba8da8c` |
| Compiler tools | `c5f1c6d55d20156bed1d9a04753ed6c3d0838321` |

## Recorded checks

Finite scan cohort qualified at the recorded actual gates.

| Gate | Actual exit | Observed scope |
| --- | --- | --- |
| build | 0 | seconds=62.64322407299187 |
| focused | 0 | methods=63; unittest seconds=6.0; seconds=6.140501511981711 |
| runtime | 0 | seconds=29.08421353896847; commands=44; Reference=32; native=96; maps=4; ELFs=12; new_independent_histories=8; reused_input_histories=0 |
| ordinary gate | 0 | commands=36; Reference=32; native=64; maps=4; ELFs=8 |
| sanitizers | 0 | commands=8; native=32; ELFs=4 |

## Independent scan scope

Build and 63 focused methods exit 0. Corrected runtime/supervisor exit 0: 44 commands, 32 Reference and 96 native observations, four maps and 12 hosts, eight new independent scan histories and zero reused inputs. All ordinary O0/O2 cells precede O1 ASan+UBSan. Zero iterations leave the cap3 guard unexecuted; repeated reads, copied sums, ordinary refusal prefixes, later parent mutation and the third-iteration guard trap match frozen literals. The first copied-control Core failure exposed existing scalar literal writeback; the separate fix snapshots word inputs instead of trusting val-header metadata. Frozen Sources/oracles and Core are unchanged; original non-loop Source refusal and failed runtime remain retained. No full-suite/performance/size/token/native-refinement claim.

The packet has eight NEW histories: empty zero, nonempty zero, one/two reads,
passing values 5, 6 and 7, ordinary Err after a copied prefix, empty Err, and a guard
failure on the third read of 6, 7 and 8. Input fields are cap/item/limit/replacement.
The helper returns Result[Value,Value] sum/prefix after resident closure; the
caller replaces/reads/drains only after normal/refused helper completion. A
third-read trap happens after two closed loan lifetimes and before caller cleanup.
These are new scan inputs, not relabeled [local](../resident-word-loans/QUALIFIED.md)
or [module snapshot](../resident-word-modules/QUALIFIED.md) cases. Call/optimization
repeats do not add independent histories.

## Admission and lifetime limits

Only the outermost while BODY receives the new direct-site permission: one sole
ordinary policy-free/non-temporary retained duty, exact explicitly typed view
formal and same checked entry/current state. Headers, nested bodies, count, edit
formals and locally owned-parent loops stay outside it. After a nested scalar
loop closes, a following outer statement may regain outer-body eligibility; that
does not admit a loan inside the nested body.

The live Ok arm still falls through without loops, transfers, propagation, using,
resource calls, acquisition/tasks or nested loans. Resident then adapter drop
before subsequent scalar work/backedge; Err closes only adapter before prefix
return. Exact parent/call/binder/catalog/module and readonly rules remain. Core
must check each concrete reference/loop edge; native callbacks/sanitizers do not
prove generic lifetimes or termination. No new Core/lowerer/ABI, escaping/generic/
iterator/public loan, performance/size/token or native-refinement claim follows.

## Retained receipts

`.research-cache/evidence/resident-word-loops-linux-20261118-local` retains actual results.

All 12 owned ELF hosts retired: 589824 allocated bytes (554432 logical bytes) recovered. No Cargo output was created; retain the active Lean cache for ongoing development.

## Next work

Run one accumulated stable regression after the scalar boundary repair, while preparing outer readonly count-body loans in scratch. Preserve once-only bounds, immutable cursors and all existing parent/backedge/escape checks.
