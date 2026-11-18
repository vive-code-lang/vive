# Nonescaping indexed word reads

The application vendors std.vector and uses get(view vec,index). The checked
word-only Core helper borrows one initialized element, copies its word and drops
the element reference. Source receives a value; the outer resource reference is
dropped on either ordinary call exit before the caller continues.

CASES.json fixes six independent histories: empty, uninitialized spare capacity,
a copied first element surviving replacement of that exact element, last/repeat
reads, exact-end refusal and UINT64_MAX refusal. Refusal is observed through the
Source Result Err; later pop/drain and release exercise retained custody. Successful
reads publish their copied value independently of the mutated resident contents.

INPUTS.json preserves prior source/runtime/observer origins and distinguishes the
three implementation transition paths. The existing length cohort's C observer
is referenced unchanged: no duplicate observer or growth policy is introduced.
Its real raw-output/free-callback tuple remains the native oracle interface.

GUARD-CONTROL.json is an optional unexecuted recipe. It adds no seventh main
history or runtime credit. Frozen expected values stay independent of compiler
outputs. Qualify the main cohort under both call modes and native O0/O2 before
recording results in QUALIFIED.md. Generic owning elements, escaping references,
public native owner entry and performance claims remain outside this cohort.
