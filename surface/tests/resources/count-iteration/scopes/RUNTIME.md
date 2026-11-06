# Count/scope behavior qualification

`runtime.py` checks the unchanged original 34 histories (31 Reader, three Lease)
and the separate five additive histories. Their literals were authored before
the compiler change. Two policies and two call styles produce 156 Reference
observations; O0/O2/fatal ASan+UBSan produce 468 native observations. These remain
39 independent histories. The primary run at Source `43280c3cd` / actual Core
build `b9856e35b` passes all 1,358 actors. All 144 native outputs were retired,
recovering 103,624,704 allocated bytes. Editor/freshness and the changed-client
follow-through retain separate gates and producing revisions.
[Compact results and restored evidence](../../../../../docs/research/results/surface-count-scopes/runtime-summary.json)
record the exact scope.

The finite plan declares 1,358 actors, 48 fresh exports and 144 C builds. It
checks exact APIs, loaded source closures, provider masks, two-word Core/C
Result transport, selected payload guards and source-map origins before linking.
Reference projections change only the single provider import, reversibly.
Native records preserve all raw words, output sentinels, event order, counters
and physical FILE/token identity. Lease projection renames only event prefixes.
A process failure or Core Fault cannot pass as a modeled Source trap.

The saved reader in `audit.py` reconstructs the pinned actors and literals from
Git, checks every retained artifact and recounts the separate prerequisites.
Its audit passes; 13 corruption groups pass normally and under optimized Python.
It checks inline `val` inputs separately from shared scalar entries, whose
snapshots use explicit private copies. Historical tool identities are recorded
facts; the reader does not require current installed tools to retain old inodes.

Only the file declaring the foreign leaves grants native export authority.
Missing, Surface-path and generated-Core grants are separately denied for each
export. Owned binaries retire after their final consumers; failed attempts and
partial products remain in the atomic receipt.

The [separate prerequisites](../../../../../docs/research/results/surface-count-scopes/admission-summary.json)
retain their own producing revisions. The receiver recounts the qualified
Reader raw leaf, fresh Lease raw leaf and typed transport receipts. Restored
release reports can be supplied at their current paths; their historical argv
basis is retained. Actual Core tools remain the reviewed six-target `b9856e35b`
build, with only paired spec documents and pinned host-text regression fixtures
in the explicitly reviewed source delta. They are not relabelled as rebuilt.

After a clean producing commit, capture its full revision and run:

```sh
python3 surface/tests/resources/count-iteration/scopes/runtime.py \
  --source-revision FULL_PRODUCING_REVISION \
  --core-source-review FULL_PRODUCING_REVISION \
  --core-tools-built-from b9856e35ba97a1109aade6c564c20d1576bc0a89 \
  --build-report RESTORED_B985_BUILD_REPORT \
  --reader-adapter-report RESTORED_READER_RAW_REPORT \
  --lease-adapter-report RESTORED_LEASE_RAW_REPORT \
  --transport-report RESTORED_TYPED_TRANSPORT_REPORT \
  --lake PINNED_CORE_LAKE --cc /usr/sbin/clang \
  --artifacts .local/r2-runtime-primary-01
```

Use a fresh canonical task directory with an existing parent. Hold source,
HEAD, helpers and tools until confirmed exit. The nine pure corruption/planning
controls in `test_runtime.py` prohibit child processes; their passing normal/-O
results establish no language execution.

Audit an original or restored completed tree without launching language actors:

```sh
python3 surface/tests/resources/count-iteration/scopes/audit.py \
  --report SAVED_TREE/report.json --artifacts SAVED_TREE
python3 surface/tests/resources/count-iteration/scopes/audit_controls.py \
  --report SAVED_TREE/report.json --artifacts SAVED_TREE
```

The reader trusts recorded execution and process observations; consistency of
saved evidence does not authenticate its history or prove native correctness.

Normal editor/context/freshness, admitted wrong-program mutations and complete
source/agent costs are separate gates. This bounded receiver establishes no
general resource or async/SSH connector, native theorem, speed, binary-size or
minimum-2× efficiency result. Keep initial failures and independent expectations.
