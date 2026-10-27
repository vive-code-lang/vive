# One opaque owner, explicit ordinary finalization

This source is frozen before implementation. Its independent oracle is the
unchanged thirteen-case [exit-policy corpus](../exit-policy.json), frozen at
`ee586cc`. The original hand-authored Core client remains a control. This directory
will exercise actual Surface generation, checked Core admission and execution,
and native stdio events through the original provider and adapter.

`resource ExitResource using close_owner;` binds an opaque Core nominal and
explicitly selects the finalizer for modeled Surface traps. `using` reuses an
existing reserved word; it does not introduce `finally` as a new keyword.
Ordinary completion is explicit: match the operation and finalizer Results and
choose the public `Report` value in source. The compiler must neither choose an
error-precedence policy nor lose zero-valued errors.

Acquisition initially appears only as a direct match scrutinee. Its successful
arm binds one noncopy owner. `edit` retains exclusive custody on both ordinary
exits; `take` consumes it on both. All ordinary paths must consume the owner.
Arithmetic/domain guards and checked Surface-helper trap returns must invoke the
selected finalizer once while the owner is live. Acquisition refusal has no
owner to finalize. After a consuming call, even an invalid returned payload must
not cause a second finalization. A trap publishes no ordinary output.

The tiny checked Core forwarding library uses ordinary, nonreserved input names
for Surface's exact named-formal mapping. It leaves the original provider intact
and retains its declaring-module foreign grant. Include that adapter in future
whole-task/token costs; it is not hidden setup or an immutable dependency.

Required source rejections are frozen in `rejections.json`. They target owner
copying, abandonment, repeated consumption, branch disagreement and unsupported
escape. Complete generated programs must also pass Core's independent checker.

This first slice excludes Core Fault, native faults, process death, asynchronous
cancellation, multiple simultaneously live owners, owner containers/transfers,
loans and general automatic ordinary-return cleanup. No resource guarantee is
claimed outside the tested synchronous profile. It does not complete all 24
resource profiles or change the public word-only export ABI.
