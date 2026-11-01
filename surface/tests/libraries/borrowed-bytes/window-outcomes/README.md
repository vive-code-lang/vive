# Call-window refusal and ordinary provider outcomes

This regression is frozen before the Surface lowering fix and normal byte
admission. [Source](source.vive) combines a call-local read-only window, reordered
scalar formals, consumed scalar copies and an ordinary error carrying a word.
The caller must retain its original values. The [provider](provider.vive) is
independent of the Surface emitter; [nine literal cases](cases.json) define the
required outputs, empty windows and domain/range failures.

At the original freeze, an internal preflight passed Surface checking but its emitted window call failed
Core admission when the refusal arm reads a possibly vacant payload. A direct
whole-root call admits. Retaining the provider's scalar inputs does not repair
the window case. Core's call rule checks the before-entry window-refusal state
as well as ordinary provider exits; the output may be absent before entry.
[Core control-flow rule](../../../../../core/spec/SPEC.md#vc-002)

The independently authored [Core control](control.vive) distinguishes the causes.
A private helper receives the window as a named bytes root, calls the public
provider without another window, and transports either ordinary outcome through
success-only tag/payload words. A refused window entry has no payload and remains
a caller failure. Core Fault retains its separate unwinding path. Imports, module
privacy and foreign grants keep their original meaning; no provider body is
flattened or new Core instruction introduced.

A private uncommitted concept passed nine Reference / 54 guarded native
observations at O0/O2/fatal ASan/UBSan. That is not clean qualification of these
frozen files or the Surface compiler. The receiver must independently admit and
execute the actual Source inline/shared and three storage forms, plus this manual
control. Its observer must check unchanged input memory and caller outputs on
false. Both type-correct wrong controls must be admitted and detected against the
unchanged literals. Normal byte admission remains pending.

The internal emitter now lifts a window call with a nonempty ordinary `Err`
payload through a private checked Core helper. The helper preserves its incoming
byte descriptor and scalar snapshots, then stages both provider outcomes in live
tag/payload carriers on success. Before-entry refusal retains the initialized
carriers and follows the caller's trap edge. The caller still checks the selected
payload domains, including discarded results, and canonical inactive padding.
Whole-root calls and window calls without error fields keep their existing
lowering. One bounded adapter is reused for each checked representation and tag
order, avoiding provider/export/private-helper name collisions. Source checking,
API identity, provider bindings, grants and the Core implementation are unchanged.
Component checks and twelve actual Core admissions pass; clean execution
qualification is still pending.

[Invalid payload expectations](guards.json) separately require refusal without
publication when either provider outcome returns 10 outside `N=0..9`. They cover
the same inputs for both `run` and `ignore`; ignoring a value cannot skip its
guard. These additional literals were frozen before clean qualification, after
the initial private implementation draft, without changing the original cases.

Any generated adapter should be private, bounded, collision-safe and reused when
its checked representation permits. Avoid a second scalar copy when the adapter
can safely consume existing caller snapshots. Measure resulting compile/artifact
costs separately; this correctness concept establishes no performance gain.
