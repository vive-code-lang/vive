# Call-window refusal and ordinary provider outcomes

This regression is frozen before the Surface lowering fix and normal byte
admission. [Source](source.vive) combines a call-local read-only window, reordered
scalar formals, consumed scalar copies and an ordinary error carrying a word.
The caller must retain its original values. The [provider](provider.vive) is
independent of the Surface emitter; [nine literal cases](cases.json) define the
required outputs, empty windows and domain/range failures.

An internal preflight passes Surface checking but its emitted window call fails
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
unchanged literals. The source fix and normal byte admission remain pending.

Any generated adapter should be private, bounded, collision-safe and reused when
its checked representation permits. Avoid a second scalar copy when the adapter
can safely consume existing caller snapshots. Measure resulting compile/artifact
costs separately; this correctness concept establishes no performance gain.
