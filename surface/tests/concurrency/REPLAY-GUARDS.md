# Surface replay guard migration

The joined-control pilot established the guard pattern. The [12 HostReference receiver updates](https://github.com/vive-code-lang/vive/compare/9694ddd78...0e1159659)
now verify the frozen packet and helper before loading code, track the actual
Lean reader's imports and native `ViveSourceIO` dependencies, and record the
`surfaceCompiler` executable identity. Existing runtime checks and all 26
packet files were preserved.

The 12 receivers and their supervisor exited 0 on historical Core
`86380d1e8` with the existing prebuilt tool cache. All 715 subprocesses
exited 0. The receivers captured 214 Reference rows, 492 native rows and
52 native `EAGAIN` events across existing histories and replay modes.
The [word-frame update](word-frames/STATUS.md) keeps the receiver's AST-only
helper loading. Its historical replay exited 0 with seven Reference rows,
eight native pointer rows and three expected Core admission refusals.
The receipt records the executable and Lean artifact identities. Their
association with the current `main` sources remains unverified.

The separate serial byte-traversal draft reached its static controls, then
exited 1. The available compiler returned `S_ARITY` for the two-edit-root
callback where the frozen packet expects `S_VIEW`. The original expectation
and failed run are retained. A matching current build is needed to check
the diagnostic and complete the replay before publishing that draft.

The [retained receipts and draft](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-replay-guard-migration-20261124.tar.gz)
are available through the evidence catalog.

```sh
python3 scripts/artifacts.py restore surface-replay-guard-migration --from release
```
