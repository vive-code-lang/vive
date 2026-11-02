# Define scalar scratch where it is used

This follow-up begins after the output-only checkpoint `5dcdcdfe`. It is a
separate experiment, not an enabled compiler mode or a claimed native-size win.
The source and fifteen literal helper histories here precede implementation.
Reuse the already frozen output-word, consumed-input, singleton and owner/resource
corpora as well; no expectation may be inferred from generated code.

Core's `core/Vive/Core/Check/Flow.lean` joins differing scalar occupancy as `maybeScalar`.
`core/Vive/Core/Check/Effects.lean` requires definite presence on reads and exact call
entry occupancy, permits scalar overwrites, and does not require scalar locals
to be vacant on return. Resource locals retain the stricter return obligation.
These source facts motivate a Surface-only experiment:

- Omit eager zeros and final drops for ordinary word **locals** in typed exports.
  Their first actual definition supplies the value. Source definite assignment
  and actual Core admission must reject a read before a valid definition.
- Keep entry/result formal initialization, success/failure masks and host output
  sentinels unchanged. Keep resource slots, cleanup handlers, payload checks,
  consumed-input restoration and the earlier temporary-output normalization.
- Shared Surface helpers still take live output formals. Define those actuals
  immediately before the call, after all left-to-right argument snapshots. This
  must work inside loops, on one branch only, after a short-circuit condition,
  and when assignment targets the source variable passed as an argument.
- Exercise standalone execution through the normal Core CLI and preserve
  source-map correspondence when testing the candidate across layers.

Screen emitted Core before native compilation, retain negative results and
compare complete matched fixtures. A smaller C file alone is not a smaller
executable. Do not remove a resource guard or infer asynchronous cleanup from
ordinary scalar definedness. Paired VC-001–004, VC-013 and VC-015 stay unchanged;
no new source/ABI or Core implementation is proposed.
