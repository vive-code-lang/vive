# Serial byte traversal composition

Qualified at `2c32ee788`; eight manual contexts frozen at `e3bf545e5` reuse
existing mutable-provider policy at `58854777f`. No compiler feature changed.
This is an existing Source serial loop/window/helper composition, not a generic
`ScopedTraversal.Plan`, callback binding or parallel traversal grant.
Both call modes pass 16 Reference/32 pointer/32 generated value-root observations
at O0/O2. Status, output publication, byte effects and native canaries match.
Late bounds Err7 and callback Err19 preserve written prefixes; parent recovery
edits the restored root. A modeled postwrite trap retains its byte write.
This original qualification measured public outcomes. A later independent
[debugger replay](README.md#observe-callback-entries-and-returns) measured the
frozen callback entry and return forecasts at c5db75ebd.
Three Source actors refuse with S_VIEW. Separate admitted same-API wrong-index
faults match all eight manual forecasts: 16 Reference/16 pointer O2 observations;
unchanged native oracles reject both products with exit 1.
All 53 expected statuses match (48x0,2x1,3x2); runner and supervisor exit 0.
306 inputs, seven tools and 162 Lean imports stay stable; provider snapshot matches.
Ten ELF/196608 allocated bytes retired. [Qualification](QUALIFIED.json) records
limits. Raw retention for that run is pending. Generic traversal semantics,
allocation/free counts, performance and native proof remain outside this study.
