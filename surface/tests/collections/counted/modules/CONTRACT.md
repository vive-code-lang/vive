# Count loop in the defining opaque-resource module — independent packet

Shahzad/CountOpaqueTests. Frozen before implementation/feedback; all new Source,
Core/Reference/native and ordinary-tool runs are UNRUN. No new grammar, ABI,
provider operation or runtime policy is proposed.

The canonical family is bag.Numbers, using actual closed vector[word] acquire,
push/pop and total drop. Its ordinary public Source retained-edit fill helper
contains the only count loop, in the defining bag module. It returns legitimate
Err(0) while retaining the exact owner. Client run acquires outside the loop,
calls fill, drains the preserved prefix, explicitly releases, and returns the
existing Report4 convention. Source owner APIs stay surface_only; native owning
entry/result exports do not become available. Private discard remains generated
trap cleanup authority, not a public callable.

The loop starts0 and snapshots guarded endpoint count. It pushes the same7 in
the selected histories. On push refusal the helper returns Err(code) immediately,
with no retry or cleanup of its retained input. With guard=true, Tiny(i) after
each successful push admits i0 then traps at i1, after two insertions. That modeled
trap unwinds to the owning caller's private bag.discard, leaving no storage and
all four caller outputs unchanged. It is not an ordinary Err or Core Fault.

Control bag-while.vive has explicit local mutable i and identical Source policy.
bag-captured.vive assigns count=0 inside the count body; the already captured
endpoint still executes three pushes. source-alias.vive imports the same bag twice
and calls its fill through the second alias. This is one canonical resource, not
two equal-layout resources.

Manual observations use existing vector observer/Reference conventions only.
Its allocator forces successful relocation before freeing the old block, keeps
the old block on allocation refusal, checks every free and leak freedom, and
checks physical unpublished trap sentinels. It does not emit pointer IDs, push/
pop call counts or pre-cleanup contents. Semantic prefix_before_trap=[7,7] is an
independent Source-policy expectation; the unchanged allocator transcript alone
cannot establish that exact intermediate prefix. Do not claim such telemetry.

No old while/count/opaque fixture is rewritten. New histories are six literals,
not a rerun/relabeling of prior32/69 cases. Current source-only component tests
may use the existing actual captured X3 declaration metadata without executing a
query. Before runtime Root must select matched actual provider/tool/grants and
qualify both call strategies through existing integration infrastructure. The
source package/allocator/Reference files are exact input pins, not native proof.

Admission negatives isolate existing ordinary rules after the new closed-profile
admission: consume before continue, immutable index assignment, transitive hidden
acquire, forged private resource binding, two-family profile exclusion and an
unused-body S_NAME. A separate no-count two-family neighbor remains S_TYPE;
do not force deeper typing through the deliberate single-family count boundary.
No marker/operation/host/transition or arbitrary imported count widening is selected.

Use existing unittest/integration harnesses. No paid/token/runtime/performance or
minimum2x result follows. Root freezes/executes/integrates; future authored
subject suggestion: `test(surface): freeze counted opaque helper behavior`.
