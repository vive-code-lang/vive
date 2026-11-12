# Importing-module count composition

The compiler now admits count loops in ordinary retained-edit helpers declared
by an importing module, using one explicit owner of the sole opaque family.
It removes the declaring-module equality restriction; complete partition,
visibility, transitive acquisition and exact custody checks remain unchanged.
Public helpers stay Source-only. No grammar or Core operation/ABI changes.

Inputs were independently frozen at `1d29ac8c6` before implementation. Root's
initial 12-method run retained the expected closed-profile refusals. With the
admission change, all semantic/API/refusal checks passed immediately; six map
subcases exposed an invalid harness expectation that every loaded module must
have emitted source lines. The [reviewed correction](MAP-ADDENDUM.md) preserves
the first failure and requires exact executable-origin sets. The unused bag
helper remains fully checked even though it contributes no source-map rows.
No source/value/API/custody oracle changed.

Final checks: 12 new methods pass in normal/optimized Python;121 existing affected
methods pass normally, and the combined 133 pass optimized. Actual provider/Core
admission, 20 Reference and 40 native observations pass in inline/shared modes and
at `-O0`/`-O2`. Public-policy count reuses H01–H05; its captured-bound variant
reuses H06. Private root, while and alias shapes additionally reuse H02. These
are six reused histories, not new independent semantic coverage. Existing
allocator telemetry limits and error-zero/trap distinctions are unchanged.

Runtime was produced from working changes on `1d29ac8c6`, recorded in its report;
Core uses the existing Linux Core115 tools and pinned Lake 4.19.0. Both paired
references move to draft 106 / contract 117; Core source lock remains unchanged.
No native theorem, runtime/deployment improvement or minimum2× result follows.
No Rust outputs were created. All own replay binaries were retired; the shared
Core Lean cache remains available for current consumers.

Published implementation:
[`9fc49c822`](https://github.com/vive-code-lang/vive/commit/9fc49c822cf92b6b670654bf3198bb2b3cf294e1).
[Raw development receipts and first failures](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-count-imported-20261112.tar.gz)
restore through the `count-imported` catalog group. All 283 downloaded files were
byte-compared with the originals; saved 20 Reference / 40 native rows match the
frozen packet without target re-execution. The original working-tree base and
compiler/harness patch remain explicit.

```sh
python3 scripts/artifacts.py restore count-imported --from release
```
