# Temporary Core-call words

This is an opt-in emitter experiment. Ordinary source admission and the default
emitter remain unchanged until independent qualification. It introduces no Core
instruction, source spelling, resource policy or host ABI.

## Proposed invariant

Only freshly allocated **word** actuals corresponding to a checked Core formal
with `entry: false` may start vacant. Named payloads must already have a scalar
destination; normalization must not allocate another slot. Wildcard payloads
that still need a domain guard keep their original ordinary output storage,
including its pre-call vacancy and per-exit restoration. This preserves the
normal emitter's source budget. Owner slots, incoming values, source locals,
Surface helper arguments/results and public output slots keep their existing
custody and initialization rules. Each eligible temporary is vacant before its
call and again before every source continuation, guard, branch/loop join and
caller return. Eligibility comes from the selected checked declaration.

On each ordinary call exit, first snapshot the selected live scalar payload into
an already-live persistent destination. Drop every temporary present on that
exit; leave absent ones vacant. Restore consumed ordinary scalar input snapshots
as before. Then check the selected Surface payload domain and continue. Never
read an absent output, restore a consumed owner, discard the selected value
before copying it, or drop an already-vacant temporary. Preserve acquisition,
retained-input and consuming-transition custody **before** payload guards.

Modeled-trap finalizers retain their existing rule: discard their ordinary
scalar outputs, then continue the trap without new cleanup-payload guards.
Ordinary failure cleanup still checks its declared payload domains. Core Fault
and native faults keep their existing distinct behavior; vacancy metadata does
not promise fault freedom or recovery.

The proposed lowering must maintain this invariant when a source call is
repeated by a loop, appears in only one branch, returns directly into an existing
Result local, consumes scalar snapshots, or uses the same source value twice.
Copying invalid raw output into a persistent scratch is allowed only as an
unobservable intermediate immediately followed by its existing guard; it cannot
become a trusted numeric fact or leak to a caller output on a trap.

## Frozen qualification obligations

- Reuse the original writeback/consumed-word literal corpus for success-only,
  refusal-only and both-exit input consumption, repeated actuals, nested helper
  overflow and invalid provider results. Keep both wrong-code controls.
- Reuse the singleton corpus, including absent success/error payloads and two
  calls in one function. Reconstruct singleton values only when admitted.
- Reuse the original and additional normal failure-scope histories: actual
  allocations, descriptors, events, malformed finalizers, Err(0), already-consumed
  owners and untouched native outputs. Both inline and shared emission must pass.
- Exercise newly frozen loop and branch clients against independent literal
  histories. Their selected Core provider and observation inputs are retained
  before changing the emitter. Check both call edges and intermediate traps.
- Run selected retained-owner transitions and helper-loop controls before any
  production switch; ordinary scalar success does not establish resource safety.
- Let ordinary Core checking reject a live output reused where a call requires
  vacancy. Scalar joins may become `maybeScalar`, and unused scalar locals may
  remain live at return; this does not relax resource custody. A missing drop
  must therefore be tested on a repeated call, not just a one-shot branch.
  Mutation controls remove a required snapshot, loop drop, input restore or
  payload guard and fail admission or the independent behavior oracle. A guard
  moved before dropping an otherwise-unused scalar is a deliberately equivalent
  boundary control, not a promised Core refusal. The emitter still normalizes
  all these outputs before guards as its stronger internal invariant.

## Measurement and review

Compare against the same source and provider using the normal emitter. Retain
emitted Core/C, source maps, actual Reference/native observations, sanitizer
failures and native symbol/section sizes. Do not infer removable native bytes
from source-level zero stores. Check the frozen 31/32/36/37-acquisition slot boundary,
including malformed ignored errors and the existing consumed-input acquisition
refusal. The lazy-local combination explicitly initializes ordinary wildcard
storage before its pre-call drop; it remains a separate experiment.
Compile/runtime speed requires controlled trials;
fixture symbol sizes are not complete deployment sizes.

The optional Opus 5.5 max-effort consultation was attempted but hit the local
session limit and produced no review. Qualification cannot cite it as approval.
