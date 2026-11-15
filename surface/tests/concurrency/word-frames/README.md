# Two-stage readonly span worker bridge: static finding

Shahzad/SpanBridge authored the source and manual expectations before target
execution. Root then ran Core admission twice on the three-procedure prototype:
both exits 0, `checked 3 procedures`; scratch command/log/exit receipts are in
`/tmp/vive-span-worker-frame-20261115/`. Reference/native execution remains unrun.
The maintained fixture changes only that source comment; its exact Git-frozen
form must be checked again by the receiver. This grants no Source permission.

1. Resolve.lean:190 permits span.open from an incoming span into local span slots.
   SlotEffects.lean:262 only reads the source, so a second reader is not denied by
   the first loan. Loans.lean explicitly permits multiple simultaneous readers.
2. Arguments.lean/checkCallArgs requires unique span actual slots, not disjoint
   backing. left_child/right_child are distinct; overlapping readonly backing is
   not prohibited. SlotEffects.lean call transfer preserves borrowed states.
3. Parallel.lean:27 accepts live incoming memory views; IR/Declarations.lean:114
   includes span. Dispatcher sees two incoming spans and six distinct worker
   actual slots. The outer local spans never directly cross its own parallel gate.
4. Direct local-span parallel instead requires mobile(span), which Predicate.lean
   rejects. Reusing one bare span twice fails uniqueness/Nodup. Frontend.lean:192
   duplicates repeated incoming bytes only; it does not duplicate spans.
5. SlotDeclarations.lean:86 requires incoming borrowed formals retained on both
   exits. Outer children retain root until dropped or a checked last-use loan end.
   checkReturn requires non-forgettable locals vacant after loan elaboration. Both call continuations drop both children;
   second-open refusal drops only the first. Root stays incoming/retained.

Existing anchors: ByteAdapters.render_frame already opens one child, calls and
closes it on both ordinary edges. core/bench/concurrency/joined-bytes/fill.vive
read_word_pair already dispatches two incoming spans to parallel readers.
core/runtime/vive_core.h:392 opens a descriptor without allocation and uses NULL
for zero count; this source review is not native execution or empty-input proof.

bridge.vive is a three-procedure witness. Dispatcher publishes diagnostic code
3/both,1/left-only,2/right-only,0/neither,255/unstarted plus normalized read words.
It deliberately returns these observations on Core ok, not a new Source error
policy. span.load bounds failure is ordinary Core err, modeling the worker failure
that a future Source adapter must join before trapping. Fatal faults/invalid host
memory are not ordinary cleanup cases covered here. Host root must remain valid
and unmodified through the call/join; readonly overlap grants no write access.

Next tests under the existing owner authorization: check this exact Core graph;
then negative direct-local capture, duplicate bare-span call and premature root
drop before child use. An omitted explicit child drop is NOT a guaranteed refusal:
Check/LoanLiveness.lean may insert a valid endLoans at last use; inspect that result. Run manual ordinary rows in Reference and native actual
pointer wrappers with a valid word-span host adapter, and EAGAIN via the real
pthread actor. Also replace dispatch with a test-only always-err body (same physical
contract) to exercise outer trapped cleanup; no parallel/runtime claim for that stub.
Opening whole roots0..len should not fail for valid roots, but both refusal edges
remain explicit. Static drops do not establish observed drop/free counts.

Explicit source-declared slot counts are reader3, dispatcher7, outer9;
elaborated literal/scratch slots still count against the actual compiler budget; no scalar slot aliases. Future Source
generation must count TWO helper entries, preserve the existing128 adapter/256 slot/
8192 line budgets, and reserve names. No blanket span mobility/duplicate exception,
Core implementation change, new ABI, performance or theorem claim is proposed.

The first receiver at f1cebe830 stopped before Reference/native execution after
Core admitted the fixture and refused all three mutations. Parent dropping was
rejected by the earlier borrowed-parameter retention rule, rather than the
forecast held-parent diagnostic. The corrected receiver checks that actual
reason; this row does not independently prove the child-holding restriction.
The original failed receipt remains separate from the corrected runtime gate.
