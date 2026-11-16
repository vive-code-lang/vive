# Typed destination publication: three bounded contracts

**Proposed/unimplemented logical syntax; all admission and execution UNRUN.**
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
exit masks. They have not yet been checked. Original Vive contributions retain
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

No fault admission/detection has run. No wider evaluation-order rule, numeric
default, automatic error recovery, rollback, ownership change, host ABI,
native proof, performance or whole-agent gain follows from freezing this packet.
