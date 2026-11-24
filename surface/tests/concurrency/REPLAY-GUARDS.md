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

The original serial byte-traversal draft exited 1 at a static control.
Its mutation added an edit formal while leaving the call's actual arguments
unchanged. The compiler returned `S_ARITY`; the frozen forecast was `S_VIEW`.
The updated runner retains that forecast, checks the arity diagnostic and
adds a same-arity call whose two edit windows overlap the same incoming root.
The latter returned `S_VIEW`. The read-only and stored-window controls also
returned `S_VIEW`. These controls exercise call arity and view admission.

The updated runner exited 0 on historical Core `86380d1e8` with the prebuilt
tools. All 54 subprocess statuses matched (48 exit 0, two exit 1 and four
exit 2). It recorded 16 Reference, 32 pointer and 32 value-root observations
across inline and shared calls, plus 16 Reference and 16 pointer wrong-index
observations. The tool identities and 261 Lean imports stayed stable. The
tool/source association still needs a matching current build. This serial
check exercises the existing loop/window/helper profile. The public Plan
selector remains open under [#75](https://github.com/vive-code-lang/vive/issues/75).

The [original receipts and draft](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-replay-guard-migration-20261124.tar.gz)
and the [updated historical receipt](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-serial-traversal-replay-20261124.tar.gz)
are available through the evidence catalog. The updated asset replaces
machine-specific paths and retains observed outcomes and file digests.

```sh
python3 scripts/artifacts.py restore surface-replay-guard-migration --from release
python3 scripts/artifacts.py restore surface-serial-traversal-replay --from release
```
