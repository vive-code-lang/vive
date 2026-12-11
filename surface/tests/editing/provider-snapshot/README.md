# Checked provider snapshots

[Provider-bound edits](../../../EDITING.md#explicit-provider-bound-command) use
[Core’s declaration command](../../../../core/Vive/Core/Declarations/Projection.lean)
in both interpreted and compiled modes. `--snapshot` returns the checked
declarations and the source files used to derive them. `--sources` omits
the declarations. Neither query executes provider operations.

The [Python adapter](../../../tools/provider_snapshot.py) compares captured
UTF-8 bytes with disk and identifies the ordered source manifest with Git’s
ordinary blob identity. Canonical paths, private bodies, unused imports and
Surface files linked into a single Core module all contribute to the revision.
When a requested import resolves to a different path, the revision also
includes the requested and selected paths. For example, moving an alias from
one loaded file to another changes the revision even if the file list and
public interface stay the same.
Moving the same files to a different directory changes that revision.

`require_current` repeats the actual Core load/check. Merely re-reading the old
canonical files misses an imported symlink retarget while its old target still
exists. Core owns import resolution; no second import parser is introduced here.
The experimental snapshot budget is 128 files and 4 MiB of UTF-8 text. These are
tool limits, not new Core language limits. Build, I/O and malformed-reply failures
cannot fall back to old facts; explicit Core source refusal retains its existing
`S_CORE_REJECTED` category.

The opt-in `recheck='sources'` experiment replaces only the final freshness
checks with Core's own loader. Initial captures still check declarations. The
source-only reply must match the ordered files and import targets before the
original checked interface can be reused. Default remains
`checked`. See the [qualification protocol](../../../authoring/provider-edits/RECHECK.md)
and [complete baseline costs](../../../authoring/provider-edits/README.md).
This internal option changes no source grammar, public Core API, host ABI or
editor admission; paired draft.70/contract74 remains compatible. Real provider
replay and matched costs are qualified at `f6d33b76`; the modest ~2% result
leaves the full checked default in place. Both modes preserve the frozen
transaction, peer and native resource histories.

The editor reads the provider through the Surface frontend by default.
Setting `--lake PATH` or `LAKE` selects the interpreted reader. Use
`--core-query interpreted` or `--core-query compiled` to choose a separate
Lake reader explicitly. Every engine reloads the provider for the final
recheck. See the [compiled workflow study](../../../authoring/provider-edits/COMPILED.md)
for the comparison at `2ff9ccb2`.

Read the [frozen contract](CONTRACT.md) for concurrent-writer, compiler-version,
foreign-code and behavior limits. This is not an atomic filesystem snapshot.
Exact changes and restorations between observations can escape detection, and
uncooperative writers can race a final check. A checked interface never certifies
unchanged provider behavior. At the original snapshot checkpoint the paired
specifications were draft.70/contract72; neither grammar, custody, ABI nor public
editor admission changed in that slice. The current companion remains compatible.

Run the component tests for malformed records, bounds, stale files and
failed or concurrent queries.

```sh
python3 -m unittest surface.tests.component.test_provider_snapshot \
  surface.tests.component.test_core_interface surface.tests.component.test_core_rejections
```

The [source recheck](source_recheck.py) exercises the real loader, including
an edit to an imported Surface helper. Run it with a fresh artifact directory
for each engine.

```sh
for engine in interpreted compiled; do
  python3 surface/tests/editing/provider-snapshot/source_recheck.py \
    --lake "$(command -v lake)" --core-query "$engine" \
    --artifacts "/tmp/vive-recheck-$engine"
done
```

The separate receiver exercises PS01–PS08 through actual Core tools, including
an identical-interface body mutation whose independently expected result changes
from 7 to 8. PS09–PS10 are transport/refusal unit controls. Use a new artifact
directory and the actual Core executable build revision:

```sh
.venv/bin/python surface/tests/editing/provider-snapshot/check.py \
  --lake /path/to/pinned/lake --core-tools-built-from REVISION \
  --artifacts /tmp/vive-provider-snapshot --report /tmp/vive-provider-snapshot.json
```

The receiver records dirty source honestly. It is source-closure qualification,
not native execution of a resource edit, proof of behavior preservation, a
performance measurement or an agent-token result.

## Isolated resource writer

[`resource_edit.py`](../../../tools/resource_edit.py) is an internal experiment,
not a flag on the public editor. `inspect(path, entry, provider, lake=...)` returns
a revision over both source closures and the authored body. `apply` accepts that
revision and exactly one replacement block. It checks the complete new Surface
graph against the captured Core interface, reloads the provider closure, rechecks
Surface files, then uses the ordinary editor's single-file atomic publication.
The shared lock, fsync behavior and noncooperating-writer limits remain intact.

The internal writer can inspect a syntactically valid Surface module with a
semantic error for repair. A rejected Core provider produces no valid snapshot.
Source-only revisions from the ordinary tool cannot authorize a resource edit.
Bodyless bindings and imported-body selections reject with `E_ENTRY`.

Nine focused transaction tests cover valid/repaired bodies, exact next revisions,
failure-scope source preservation, same-interface provider changes, changed
cleanup exit contracts, stale retries, owner leaks, malformed/injected bodies and
changes during validation. Their provider projection is a disclosed test double;
the separate execution receiver must use actual Core tools. Both specs retain
their current public admission boundary; promoting this writer is a later gate.

Inspection also reloads the provider closure after Surface checking. A staged
transitive symlink retarget could previously return an already-stale token even
though the writer refused it. The [independent regression](inspection-retarget/README.md)
preserves that distinction; byte checks alone cannot detect changed resolution
while the old canonical target remains intact.

## Recorded qualification

The [source-closure replay](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/provider-bound-edits/snapshots.json)
passes all eight real-loader controls at `15742687`. The
[edit execution replay](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/provider-bound-edits/edits.json)
uses clean `19296510` source and Core tools rebuilt at `2247987d`: 48 Reference
and 144 native observations pass across inline/shared emission and O0/O2/fatal
ASan/UBSan. Two accepted edits preserve expected success, ordinary-error and
modeled-trap results. Stale retries, an unused provider change and a live-owner
leak refuse without changing the target. Frozen expectations are `ae9c9a09`.

The original client fixture used an unsupported bare call statement; `7a662c42`
corrected it to bind the cleanup result before the execution expectations were
frozen. No failing behavior expectation was changed to accept implementation
output. The fixture uses pure record owners; physical resource release remains
outside this experiment. All 748 Surface unit tests pass at this checkpoint.

```sh
.venv/bin/python surface/tests/editing/provider-snapshot/execute.py \
  --lake /path/to/pinned/lake --core-tools-built-from REVISION \
  --artifacts /tmp/vive-resource-edit
```

After merging Core's disposal-demand optimization `f8cba68e`, the separate
[reconciliation](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/provider-bound-edits/disposal-reconciliation.json)
rechecks 64 retained resource/peer exports and finds byte-identical C. It does
not relabel their older runtime receipts or prove general backend equivalence.

The later [independent physical-file holdout](../physical-files/README.md) adds
72 scripted Reference observations and 216 native calls at `99db18f3`, including
144 real opens and closes with checked contents. It uses the normal emitter and
actual provider-bound edits. Keep that physical evidence separate from the pure
record fixture above and from the peer's earlier terminal-optimization review.

The [transaction controls](TRANSACTIONS.md) now pass after the inspection repair:
imports, concurrent processes, interrupted replacement and uncertain durability
retain their intended outcomes. A fresh source-closure replay also passes all
eight controls after the Core import refactors. The
[post-merge reconciliation](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/provider-bound-edits/import-isolation-reconciliation.json)
at `107275c2` checks 82 retained admissions and 76 byte-identical C exports with
tools rebuilt at `e80a884f`. These comparisons do not rerun or relabel earlier
physical-effect and runtime receipts.
