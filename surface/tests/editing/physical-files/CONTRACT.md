# Physical resource edit holdout

Jeff / Mogball supplied the six adjacent sources and literal histories during
the independent review of public `dc33cc70`. They are retained byte-for-byte;
that prior terminal-optimization review is separate from this edit experiment.
Their ordinary project license applies. The private handoff archive also retains
the original receiver/results; no external machine path or credential is needed
by this new receiver.

Freeze this extension before its receiver. Run the **normal** emitter throughout.
Use actual provider snapshots for all inspections and edits, separately for the
pure scripted provider and the authorized native file provider. A successful
edit is Surface validation only; the receiver must separately execute both sides.

1. **Original:** all twelve `helper-histories.tsv` rows hold unchanged.
2. **Helper edit:** replace only `choose`'s `return Err(0);` with `return Err(3);`.
   Only `11 22 1` changes, from `1 1 0` to `1 1 3`. Acquisition refusal `249`
   still reports `Err(0)`; malformed finalization `99` still traps with untouched
   sentinels. Provider events and the empty live-file state stay unchanged.
3. **Resource edit:** replace `run` with the block in `run-body.txt` using an
   explicit `keep` acquisition and postfix failure propagation. All stage-two
   expected results and events remain unchanged. Success consumes explicitly;
   helper errors and modeled traps settle the live owner through distinct paths.

Use both inline/shared exports, actual Core Reference traces for the pure
provider, and Clang O0/O2 plus fatal ASan/UBSan for the physical provider. The
three stages require 72 Reference and 216 native observations. Each native group
opens and closes eight real files across twelve calls: 144 successful opens and
closes overall, with contents checked and no file live after any observation.
Keep attempted acquisition refusals separate from successful opens.

The C leaves are trusted adapters, not checked implementations. These finite
Linux tmpfile histories do not cover asynchronous I/O, OS-level close failure,
concurrent resource access or arbitrary foreign side effects. Physical events
must not be reported as Reference effects. An edit failure or skipped execution
stage fails qualification; stale retries must preserve the new source bytes.
