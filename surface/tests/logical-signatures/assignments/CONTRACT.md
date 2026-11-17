# Typed destination publication: three bounded contracts

**Finite Core-control and logical Source paths now qualify below.**
This packet isolates three unsigned64 word-control contracts from the
[expression/publication proposal](../../../design/token-syntax/README.md).
It does not settle production arithmetic defaults, add an implicit rollback
policy or require the proposed syntax to remain unsupported.

`CASES.json` freezes six independent literal histories per family, 18 total,
before any control/candidate admission. Expectations come from the explicit
contracts below, never a compiler, generated Core or observed output. Parse
all full-width JSON integer literals exactly, without floating-point conversion.

The plain Core in `controls.vive` and scalar adapters in `callers.vive` are
**new, independently hand-authored controls**, not imported or compiler-generated
implementations. They use existing Core word operations, ordinary calls and
exit masks. Their original admission status is preserved at the packet revision. Original Vive contributions retain
the root [LICENSE](../../../../LICENSE) and [NOTICE](../../../../NOTICE).

## A: checked self-addition

`assign_checked_add(edit value, val amount)` evaluates checked
`value = value + amount`. If the unsigned64 sum is representable, return OK
and publish the exact sum. Otherwise return ordinary ERR with the old
destination unchanged. The Core control first checks amount <= MAX-value,
then writes only on success; its ordinary wrapping add is safe after that check.

The literals include0+0,0+MAX,MAX+0,HIGH+(HIGH-1)=MAX and both HIGH+HIGH and
MAX+1 refusal. The latter retain HIGH and MAX respectively; publishing their
wrapped0 on refusal is wrong.

## B: a pure producer with a fresh success-only result

`maybe_value(val fail, val offered)` returns fresh offered on OK iff fail==0.
For any nonzero fail, including2 and u64MAX, it returns ordinary ERR with no
fresh output. The parent performs
`value = maybe_value(fail, offered)?`.

On producer refusal, the RHS has no datum to assign, so the parent retains its
old destination. On success, it assigns the exact offered word. The six cases
include offeredMAX, replacing oldMAX by0, top-bit values, failure1/failure2/
failureMAX and oldMAX retained despite offered0. Fresh-output occupancy on
refusal is also an admission obligation in both producer declarations; a
status-only observation cannot establish it.

## C: producer writes survive its later refusal

`editing_producer(edit value, val fail, val offered)` first publishes
value = value +% 1, then returns ERR if fail!=0; otherwise it produces fresh
offered on OK. The parent performs
`value = editing_producer(edit value, fail, offered)?`.

A refused RHS does not perform the assignment, but it does **not** undo the
producer's already published edit. Failure from old0 leaves1; failure from
HIGH leaves HIGH+1; failure from MAX leaves0, never restoredMAX. On success the
parent overwrites the incremented destination with offered, including MAX,
HIGH or0. The explicit val formals separate offered/fail from the edited
place, leaving no LHS-versus-RHS snapshot or aliasing-policy ambiguity here.

## Observation and future gate

Concatenate controls.vive and callers.vive under a fresh owned /tmp path.
`CALLERS.json` names two one-word roots per family. Status1 means the inner
assignment returned OK; status0 means it returned ordinary ERR. The value
root returns the full destination **after either inner exit**. Each adapter
captures both continuations and itself returns ordinary OK with one word.
Compare both roots; neither status-only checking nor packed status/value
scores preserve this contract. Two pure replay observations remain one
history, not two independent histories.

The adapters initialize an internal editable Core word from the outer host's
by-value initial argument. This is ordinary Core formal writeback observed
through a returned scalar. It does not establish mutation of the C/Python
caller's input storage, any cursor input region, or an external buffer.

First admit the actual hand-authored control+caller program with prebuilt Core
tools, then observe both scalar roots through the maintained word Reference
reader and actual native exports with exact unsigned64 arguments/results.
Inspect the generated C declarations instead of inventing a native multiple-
result ABI. No foreign grants, OS adapters, buffers or Rust builds are needed.
Only a separately pinned future candidate elaborator may then compile
proposal.vive and rerun these unchanged literals/callers. Generated candidate
Core remains derived output and not authored control material.

Three targeted fault families must eventually be detected by that unchanged
full oracle, separately from positive admission/runtime credit:

- A publishes wrapping0 on overflow: A04 must remain ERR/MAX.
- B assigns offered on a refused call: B05 must remain ERR/HIGH, not ERR/MAX.
- C restores the pre-call destination on refusal: C06 must remain ERR/0,
  not ERR/MAX. Discarding the already published increment is not valid staging.

The three fault controls are now executed in the separate gate below. No wider evaluation-order rule, numeric
default, automatic error recovery, rollback, ownership change, host ABI,
native proof, performance or whole-agent gain follows from freezing this packet.

## Executed control and Source paths

Receiver `9c62a2944` runs both lanes with the locally built `2aa35762d` compiler.
Each lane passes five commands, 36 Reference and 72 native O0/O2 observations
on the same 18 histories. Six actual C prototypes are checked before ctypes.
The C06 refusal returns0 in both lanes and optimizations, retaining the callee's
published wrap instead of restoring MAX. Both lanes' output guards pass; each
retires two owned libraries (32 KiB). These are matched lane/accessor repeats,
not additional independent histories.

[Qualification](QUALIFIED.json) keeps the new authored Core baseline separate
from actual Source elaboration. The separate fault gate below detects the three proposed families; broader
ownership/aliasing, native proof and efficiency gates remain open. No production numeric default follows from these word controls.

[Verified Source/control replay receipts and restoration](../../../../docs/research/results/logical-source-replay-linux-20261116.json)
retain the exact producing/build pins, matched repetitions and first failures.

## Admitted publication faults

Receiver `bf97faafb` uses the unchanged literal witnesses A04, B05 and C06
with the locally built `2aa35762d` tools. All three deliberately wrong Core
programs admit, then reach their frozen wrong ERR/value tuples in Reference
and native O0/O2. All 15 commands exit0; runner and supervisor exit0 with
stable HEAD. Six Reference and twelve native accessor observations provide
nine complete tuple detections over three reused histories. Every status-only
check survives, demonstrating why the destination value must also be observed.

The six owned libraries were retired after inspection (96KiB allocated).
[Fault recipes](FAULTS.json) and [receiver](faults.py) remain separate from the
positive Source compiler evidence. They test oracle sensitivity, not exhaustive
compiler correctness, a new rollback rule or a numeric default. [Fault receipts and restoration](../../../../docs/research/results/logical-assignment-faults-linux-20261117.json)
are independently release/download/restore verified; the original positive Source
replay remains separately retained.
