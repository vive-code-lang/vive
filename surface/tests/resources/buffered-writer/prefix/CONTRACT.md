# RP-01 proposed known-prefix extension

Four new manual proposal histories; no implementation or execution. Original
eight writer histories and four acquisition/queue additions remain immutable,
separate cohorts. The existing Source program, private Report policy, public
arguments and scalar wire can stay byte-identical.

The provider contract broadens flush refusal deliberately: retained Dirty means
the same owner identity remains live, not unchanged contents. An explicitly
scripted first flush requests exactly one byte from a real descriptor write.
Only an actual return count1 permits this known-progress result. The provider
removes that prefix from its queue, keeps the one-byte suffix in Dirty, and
reports adapter stop Code0 or7. The code is an ordinary adapter stop signal,
**not** a claimed OS errno or spontaneous kernel short write. This experiment
does not establish behavior for a two-byte request returning a short count.

An explicit retry writes only the remaining suffix, not the original buffer.
On success the queue becomes empty/Clean. A subsequent pre-write refusal keeps
the current one-byte suffix unchanged and performs no write. Discard consumes
Dirty, records/discards only that suffix and closes the descriptor without
writing it. Its sink already contains the known prefix, which discard cannot
undo. Consuming close/discard errors still occur after successful real close.
Clean means the application queue is empty, not durable or fsync-complete.

All ordinary transition snapshots use the same W17 identity; prefix refusal has
Dirty with one remaining byte. Exact events below are proposed independent
observer vocabulary: `write-prefix:W17:BYTE:errCODE` is emitted only after actual
count1 and queue advance; `write:W17:BYTE` is suffix completion. The ordinary
pre-write event `refuse:W17:CODE` does not advance the queue. The event after a
terminal observes Dead/empty and fd closed. Sink must be reread independently;
queue/suffix and discarded bytes must be observed, not copied from expectations.
Configured plan order is not evidence that the actual write occurred.

Existing S-OWNER-003 already permits contents mutation across retained ordinary
exits; Core owner masks remain Dirty->Clean success / Dirty refusal. No new Core
permission or owner identity interface is indicated statically. Existing Source
explicit retry/abort paths and all-cause Report variants suffice. The trusted
native provider needs new physical flush actions and variable queue length;
the current two-byte-only actor cannot be relabelled as this implementation.
Likewise the current scripted Core model preserves both queued byte fields on
refusal: its old scalar score could coincide without modelling prefix progress.
An extension would need an explicit remaining extent/position state; Reference
still would not establish actual file bytes or events. Do not infer progress
from equal public scores or custody masks.

CASES contains only authored actions and literal expectations. Provider wiring
and exact callback entry points remain Root's choice after review; these actions
are not accepted inputs to the existing model.source API yet. No Source effect
or helper call-count claim follows. Physical write/close counters are proposed
native observations only. Unknown/ambiguous progress, actual zero/error/other
write counts, durability, asynchronous completion and new runtime rights remain
unsupported. No Source/Core/compiler/tests/build/Git actions authored this plan.
