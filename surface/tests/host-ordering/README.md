# Borrowed host-ordering controls

This is the next contract freeze for [#74](https://github.com/vive-code-lang/vive/issues/74),
following the [metadata prerequisite](../../../docs/research/results/host-schema-selection/summary.json).
Surface host-record admission and Source spelling remain open. Read the
[cross-layer plan](../../../docs/research/host-ordering-contracts.md) before
confusing packed, prepared-token and original-object host controls.

The [36 stable ordering cases](behavior.json), frozen at `4dcb3af2d`, were
manually derived before a receiver. Root and Astra reviews agree on their
literal decisions; neither Core nor a retained Python/Rust oracle generated
these expectations. Code zero is ordinary successful ineligibility.

The [twelve provider controls](provider-cases.json), frozen at `794c15428`,
separately preserve legitimate error zero, nonzero errors, wide/maximal payloads,
and successful false-as-zero. `public_host` means Reference `runHostObserved`:
its false outcome publishes no words. Direct native Rust with a result live on
both exits instead retains `(false,value)`. The
[checked capture wrappers](capture.vive) make internal error fields observable
through successful tag/value results.

[provider.vive](provider.vive) and the capture wrappers have actual Core
admission preflights (seven/thirteen procedures). The
[input-only Reference observer](HostReference.lean) typechecks. Its input tape
contains only identifiers, procedures and host values; expected answers stay
with the receiver. No host program has executed for these new controls yet.
The first capture authoring attempt used a bare empty `err`; Core rejected it
before execution. The corrected `err -` preserves the existing header rule and
all frozen values/exit predictions.

Next qualify these exact stable host values through Reference and freshly
built native Rust, including input validity, retained internal errors and
explicit host projection/lifetime obligations. Only then freeze actual Source
forms, guards, helper forwarding and rejection behavior. These controls alone
add no Source capability, lifetime/purity theorem, sortedness guarantee,
performance result or whole-agent token result.
