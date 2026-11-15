# RP-01 candidate: two-byte queued writer, zero-progress refusal

Proposal only; no compiler, Core, native or provider execution. This is a missing
writer lifecycle control, not a new language feature or complete RP-01 coverage.

Use two opaque ordinary Core resources, `Clean` and `Dirty`, both owning the same
native writer identity. The provider owns an actual file descriptor and a
separate fixed two-byte application queue. Source cannot unpack either nominal
or reconstruct an owner from a word. A native fixture table is implementation
state behind trusted leaves, not a general runtime registry or identity proof.

* `open_writer` acquires Clean. Only the success exit owns anything.
* `queue(Clean,a,b)` consumes Clean and returns Dirty on success. Its declared
  refusal returns the original Clean; no queued data or output is changed.
  The eight proposed histories use successful queueing only.
* `flush(Dirty)` success writes both queued bytes in order, empties the queue and
  returns Clean with the same writer identity. A **scripted pre-write refusal**
  returns the original Dirty identity and both original bytes, with Code including
  zero. It performs no write. Retry is explicit and bounded to one more call.
* `discard_dirty(Dirty)` explicitly discards the recorded queued bytes and closes
  the descriptor. It consumes on both ordinary exits. It is Dirty's selected
  modeled-trap terminal; it never calls flush and never writes queued data.
* `close_clean(Clean)` closes the descriptor and consumes on both ordinary exits.
  A configured terminal error, including zero, occurs after real close. Retry of
  either consumed terminal is invalid. Native invalid/duplicate identity or a
  real close failure is a harness failure, not a fabricated retained outcome.

Clean means application queue empty, **not** synced, durable or crash-safe.
Use unbuffered descriptor writes rather than a buffered FILE stream: abort must
not invoke fclose/fflush with pending stdio output. For this first control, real
short writes, zero writes or OS write errors are explicit unsupported/fatal
adapter observations; they must not enter the pre-write-refusal arm. In
particular, a positive short write followed by error cannot restore original
Dirty plus an unchanged sink. Known-prefix/remaining-suffix or uncertain-progress
outcomes require a separate future contract. No fsync guarantee is proposed.

The native observer must inspect actual whole-file bytes after terminal cleanup,
the queue and identity immediately at each ordinary transition, exact ordered
events, discarded bytes, terminal count and final liveness. Snapshots in CASES
are independent expected values, not an instruction to echo input. Emit an event
only after the named action happens. Actual write success and scripted refusal
must remain distinguishable. On a modeled Source trap, cleanup is observed but
no ordinary Report is published (pointer outputs untouched; value-root zero).

Source selects explicit exhaustive reports: Done, Retried(first error),
Discarded, Flush(first error), FlushAbort(first error, abort error),
Retries(first error, second error), RetriesAbort(first, second, abort),
Close(close error), RetryClose(first error, close error), or
DiscardFailure(abort error). Tags/word ABI are not frozen here. This policy keeps
all observed ordinary causes and treats Err0 as ordinary data. No implicit error
precedence or `using` default is requested.

## Existing entry points and feasibility

`surface/compiler/core_calls.py:366` `bind_transition` checks one opaque incoming
owner and one vacant returned owner; its success/err masks support exactly
Dirty->Clean / retained Dirty. Scalar inputs must remain present on both exits.
`surface/compiler/checking.py:359` binds these declared Source transition sums;
`surface/compiler/ownership.py:233` requires each fresh selected owner to be
settled before leaving its arm. Retry can be nested direct matches, without an
owner-carrying loop or helper escape. `nested/transitions/{library,program}.vive`
already demonstrates retained original identity versus transferred nominal.
`commit-ticket/{provider,program}.vive` demonstrates explicit all-cause policy,
Err0 and consuming terminal errors; its external-commit semantics are different.
`operation_units.py:6` is the one-view/one-dependent-duty profile, with singleton
terminal payloads and a checked anchored root. This independent unanchored
writer does not need it and must not borrow its rights implicitly.

The checked provider must unpack/repack the exact handle on refused flush, pack
the same handle under Clean on success, and leave exactly one declared owner on
each ordinary exit. Core opacity/custody do not establish queue contents or
foreign action truth. A data-only checked Core provider may model those values
and masks independently; actual writes and event/identity evidence need C leaves.
No missing Source/Core interface was found statically for this bounded protocol;
actual admission remains unrun and must precede that claim.

Next after contract agreement: freeze a complete explicit-match Source client,
checked provider and the literal CASES; independently implement native descriptor
observer; run inline/shared Core admission, Reference values, native bytes/events
and custody refusals. Wrong retry-after-consume, copy, Dirty abandonment, wrong
nominal close and lost-queue mutations must be checked separately. Do not adapt
oracles to target output. Existing readonly-file and SSH profiles stay unchanged.
