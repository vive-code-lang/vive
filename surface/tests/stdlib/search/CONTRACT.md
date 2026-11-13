# Ordinary sorted-word search

Package the delivered overflow-safe binary-search policy as std.search, with
explicit defining-module Index/Value domains and Bounds outcome. Public lower
and upper endpoints retain their standard half-open meanings. Sorted unsigned
input is a caller precondition, not a checked type or runtime validation pass.
All incoming views are readonly and nonescaping. No package resolver, compiler,
Core operation or ABI changes.

Freeze the three-module client and eight manual window outcomes before the
module implementation. Reuse exactly the pinned sixteen original search
literals; scalar lower/upper projections reuse those indices and are not new
numerical holdouts. Both the direct client and its policy dependency import the
same std.search identity. Exercise both normal export modes through real Core,
Reference and independent typed native callers, full outcomes/indices, unchanged
backing/canaries and trap sentinels. Existing optimized Core search remains the
retained strong control; packaging is no performance or whole-agent claim.
