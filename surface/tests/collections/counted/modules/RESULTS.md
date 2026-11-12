# Bounded opaque-helper count composition

The development change admits count loops in defining-module retained-`edit`
helpers for one canonical opaque resource family and one checked provider.
Graph preflight and the later typed check retain complete module partitions;
the latter reconstructs current declarations rather than trusting an approval
flag. Existing Core operations, checked exit masks and native ABI are unchanged.
Public owner operations remain Source-only.

The Sources and original predictions were frozen at `e82c65bd2`, before the
implementation. November12 execution used working changes on `c2f6ae7c9`.
Actual Core tools came from the existing Linux Core115 build at `0bf10544d`;
`git diff 0bf10544d c2f6ae7c9 -- core` is empty. Its pinned Lake is4.19.0.
The retained runtime receipt explicitly records its base and changed paths;
it is a development run, not a clean-commit performance qualification.

| Check | Result |
| --- | --- |
| Explicit while baseline before the admission change | 2 Reference /4 native observations pass |
| Maintained real-provider integration | 16 Reference /32 native observations pass |
| Existing count/module/forwarding/scope regressions | 106 methods per normal/optimized Python pass |
| New independent behavior and linked-authority checks | 15 methods per normal/optimized Python pass |
| Scalar/parser unit suite | 77 methods pass |
| Paired references | Draft105 /contract116; unchanged Core source lock |

Integration uses both inline/shared lowering and native `-O0`/`-O2`. Six literal
histories cover zero trips, three pushes, first/growth refusal with legitimate
error zero, partial-work trap cleanup and a captured bound despite body writes.
The while and alias positive shapes each additionally reuse the successful
three-push history. Counts include these separate runs, not new independent
histories. The allocator observer is unchanged: it forces relocation and checks
frees, leaks and unpublished trap sentinels, but emits no pointer IDs or direct
pretrap item prefix. No actual API call-count telemetry is claimed.

Initial component runs preserved two genuine harness mistakes: absolute paths
were expected where established maps use logical relative names, then the first
correction referenced an unbound local. Both were corrected without changing
semantic expected values. Two frozen diagnostic predictions also encountered
earlier valid refusals; the [reviewed addendum](DIAGNOSTICS.md) preserves the
predictions, observed priority and additive isolated custody checks. An existing
public-resource scope control initially changed error class; preflight now checks
explicit opaque-family authority before its scope exclusion, preserving that old
`S_RESOURCE` refusal. Its original failing run is retained.

Full historical Python discovery was intentionally interrupted during unrelated
evidence/accounting validation; it is **not** a passing full-suite claim. The
affected language tests and complete Source→Core→Reference/native flow above
are the completion checks for this bounded change.

The feature does not admit importer-defined owner/count loops, several resource
families/providers, failure scopes, private operation units, host/span/projection
mixtures, stored owning outcomes or owner-returning Surface bodies. It establishes
no native theorem, performance/size win or minimum2× whole-agent result.

Raw receipts, original harness versions and first failures are in the private
[evidence release](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-count-opaque-20261112.tar.gz).
The catalog's `count-opaque` group restores all246 files; downloaded bytes were
compared with the originals and its saved16 Reference/32 native rows were checked
again against the frozen expectations, without re-executing targets:

```sh
python3 scripts/artifacts.py restore count-opaque --from release
```

The implementation and maintained checks are published at
[`d36dad45a`](https://github.com/vive-code-lang/vive/commit/d36dad45a0efd048d2ae73be5e4b3329484d8a13).
This release contains the original development-run compiler patch and the later
priority-only regression fix separately; it does not relabel the dirty run as a
new execution at that commit. No Rust build outputs were created; all own native
replay binaries were retired. The shared2GiB Core Lean cache is deliberately
retained for current development.
