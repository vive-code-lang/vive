> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# E6 — Go: inferred per-parameter escape facts cross package boundaries through export data (observed)

Toolchain: go1.26.1 linux/amd64 (`GOTOOLCHAIN=local GOPROXY=off`, private `GOCACHE` under `build/`).
Sources: `p/p.go.A`, `p/p.go.B` (the **only** change: `Add` also does `sink = a`, same signature), `main.go`, `main_noimport.go`.

## Attempts and environment defect (preserved, not repaired)
- Attempt 1 (`raw/attempt1_*.log`): `go build` failed on VCS stamping (`error obtaining VCS status: exit status 128`).
- Attempt 2 (`raw/attempt2_*.log`, with `-buildvcs=false`): package `e6/p` compiled and printed its escape decisions. The
  build then failed in the **local GOROOT**: `internal/abi/map_swiss.go:25:2: ctrlEmpty redeclared in this block`
  (a stray file from an older Go release next to go1.26's `map.go`). I did not modify the toolchain or use the shared
  cache, so nothing needing the runtime could be linked or run. Expected output `42 5 true` (`EXPECTED.txt`) is **unrun**.
- Fallback (`run_compile.sh`, `raw/compile_A.log`, `raw/compile_B.log`): `go tool compile` for `e6/p`, then for `main`
  against `p`'s archive through `-importcfg` (compile only).

## Observations
| | version A | version B (body-only edit of `p.Add`) |
|---|---|---|
| `p.Add(a, b *int)` | `a does not escape`, `b does not escape` | **`leaking param: a`** (flow `{heap} ← a` from `sink = a`), `b does not escape` |
| `p.Keep(a *int)` | `leaking param: a` | same |
| `p.Same(a, b *int)` (returns `a == b`) | `a does not escape`, `b does not escape` | same |
| caller `x, y := 40, 2; p.Add(&x, &y)` in package main | no heap move (stack) | **`moved to heap: x`** |
| caller `z := 5; p.Keep(&z)` | `moved to heap: z` | same |
| `p` archive sha256 prefix (`go tool compile`) | `e5e6e976ffcbafdd` | `459b51c7634a3d35` |
| `go list -export` export file sha256 prefix (attempt 2) | `5d4f9cf54e82a385` | `932012700e05ecf0` |

`raw/main_decisions_diff.txt` shows that the only differences in `main`'s decisions are the new `x` heap moves.

## Interpretation
- This is the "backward inference" the owner proposed, as implemented by a production compiler for **optimization only**:
  the compiler infers per-parameter escape tags from callee bodies and exports them. Callers in other packages use
  them to stack-allocate. It never changes typing or acceptance.
- Costs: (1) a private body edit changed another package's allocation behaviour (performance non-modularity);
  (2) it changed the exported artifact, so dependents must recompile even though the API is identical (incremental-build
  invalidation). (3) An address comparison (`Same`) is treated as non-escaping, consistent with LLVM's
  `captures(address)` distinction in E5.
- If such an inferred fact were promoted to a **type** property (e.g. `escapable T`), version B would also have changed
  which *callers type-check*, a private edit breaking downstream source. That is the modularity hazard this
  experiment makes concrete.
