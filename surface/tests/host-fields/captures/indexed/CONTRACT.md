# Indexed leading host captures — partial initialization

Selected bounded extension of S-LIBRARY-010; implementation and new qualification
are pending. Preserve the earlier field-only freeze and record its indexed
refusal as deliberately superseded, not as a historical passing acceptance.

A leading function capture may select one host-record element in an initializer
rooted at an actual explicit incoming HostType. Examples:

```vive
view row := store.rows[position(n)];
view names := order.conditions[position(n)].fields;
```

Existing checked field edges may precede/follow that one indexed selection. The
final exact kind remains a host record or host slice, including slice.str. The
borrowed receiver must still start from an incoming root, never another capture.
An ordinary scalar index may read an earlier capture through already-admitted
scalar paths; this does not grant a borrowed root or helper-actual authority.
Resolve schema shapes before validating each index exactly once. Contextual u64
literal positions and ordinary numeric-domain index expressions keep their rules.

Receiver field callbacks precede index evaluation, including its calls and
guards. A helper/index/domain/get failure traps; it publishes no capture and
creates no ordinary error payload. Initializers run in declaration order; no
later initializer executes after failure. Selected backing must remain valid for
the synchronous call. Indexed capture selects a descriptor, not a deep snapshot,
getter purity, no-copy theorem or physical load-count guarantee.

## Exact partial-initialization obligation

At initializer k, captures 1..k-1 are live. Current receiver intermediates are
separate temporaries. An index-expression or get failure must clear only those
live intermediates, then settle earlier captures LIFO and take the pre-function
failure continuation. The failed destination stays vacant and MUST NOT be cleared.
A final field after successful get has no modeled refusal; clear unused receiver
handles after selecting the final descriptor. Publish k only after success.

Body traps settle all successfully initialized captures LIFO. Normal return
checks its result first, then settles this function's captures. Callee normal
return preserves caller captures; callee initialization failure settles its
successful captures and temporary receivers before the caller's failure cleanup.
Loop zero/back/break/continue paths retain function captures. Exact typed slots,
not numeric initialization or occupancy guesses, enforce these states in Core.

## Limits and independent gate

Keep function-leading declarations only; nested/interleaved captures, two indexed
record selections in one initializer, text element/capture, bare copy, captured
receiver, annotation, rebinding, actual/return/packing/escape, mutation and resource
mixtures remain excluded. Existing depth/slot/line/token and public schema
closure rules apply. No public capture type, parser spelling, Core instruction,
ABI or reviewed-source lock change is planned. Native callback exceptions and
invalid backing remain outside modeled cleanup.

Before code, freeze Source programs, manual values/traces, a handwritten Core
partial-initialization control and refusals. Cover first-initializer guard/OOB,
later failure after one/two live captures, success/body guard, receiver-before-
index, no later-initializer effects, and inline/shared caller/callee failure.
Retain ordinary field-only captures and scalar/text/Bytes regressions. Use actual
Core admission/Reference and original-object native safe/raw observers, baseline
before candidate. Source accessor controls may compare stable values only;
manual Core owns exact capture traces. Native callback traces are not clear or
physical get counters. Do not claim general lexical captures, full ordering
parity, native refinement or minimum whole-agent efficiency from this finite gate.
