# Byte libraries that work together

Ordinary Source byte/value/domain modules can compose in an entry-rooted acyclic
graph under the existing loader budgets. A client may call std.bytes and std.be,
or two policy modules that share a common implementation and canonical domain.
No global search, implicit download, Core operation or ABI is added.

Every function has a Source body; Core bindings, projections, forwarding,
records/resources and host/Words carriers stay outside this extension. The root
exposes an explicit public Bytes view/edit API. Individual functions retain their
single-root capabilities, descriptor nonescape, visibility and checked reborrow
frames. All declarations are checked, including unused ones. Domain/value-only
dependencies need no artificial byte API. Bound-Core/forwarding profiles retain
their separate rules.

The [contract](CONTRACT.md), [nineteen manual histories](CASES.json), sibling and
five-module diamond were frozen at `867033063` before admission changed. Actual
old Source checks reject both with S_VIEW. Vendor sources match the exact Git
revision in [VENDOR.json](VENDOR.json). The sibling retains fill effects when a
later big-endian write refuses; the diamond preserves earlier writes on a later
narrowing trap, canonical type identity and readonly reborrows.

Twenty-four focused methods pass normally and under optimized Python; 81 units
pass. They exercise complete original/Linked inventories, private/root/mode
boundaries, shared aliases, module/depth budgets and connected/disconnected
cycles. A missing-semicolon record actor initially tested syntax instead of
admission; corrected only that fixture. Both runtime attempts pass. After the
first, an additive Linked depth/alias check tightened the independent metadata
gate; final runtime repeats the same nineteen answers without enlarging them.

The final actual run exits 0/report passes: 102 commands, 38 Reference /
76 native observations across inline/shared and GCC O0/O3. Normal CLI/API/body
inspection, twelve exports and real Core admission pass. Independently typed C
consumers check full results, final bytes, canaries and trap sentinels. All 24
executables were retired: 384,344 logical / 401,408 allocated bytes per run.
The original and final runs remain distinct; do not add their repeated cases.
No Rust output was produced; active shared Core tools/cache remain retained.

The staged [document-index client](../../algorithms/storage-uvarint/document-index/README.md)
also passes its unchanged 28 literals through the public replay: 56 Reference /
112 native observations. Its Rust-host baseline/consumer remains a separate
application gate. Current producing base is `867033063` plus captured compiler/
test files and prebuilt Core tool identities, not a clean-commit or fresh build.
Paired D150/C161 changes no Core source grammar, operation, ABI or reviewed lock.

```sh
python3 surface/tests/libraries/byte-module-dag/runtime.py /tmp/vive-byte-dag \
  --head "$(git rev-parse HEAD)"
```

Use an unused output path and stable HEAD/compiler/tools. The immutable
[private release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
retains both attempts, the malformed-record failure and all original check
receipts: `source-byte-module-dag-linux-20261113.tar.gz`, 377 files /
2,032,085 bytes (395,445 compressed), SHA256
`04b9c0713a4c6734e97306c4d8f6af596c3a83ebd1cdfde82b9d02995d60ab24`.
[Compact retention summary](../../../../../docs/research/results/source-byte-module-dag-linux.json).

```sh
python3 scripts/artifacts.py restore source-byte-module-dag-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/source-byte-module-dag-linux-20261113/review_saved.py \
  .research-cache/evidence/pattern-in-scope/source-byte-module-dag-linux-20261113
```

Fresh download, exact member bytes/modes/digests, catalog restore and optimized
saved inspection exit 0. The saved reader executes no target. All 62 final
captured inputs match implementation `004915250`; recovery is `ec851f838`.
The separate document-key evidence here is its original exit/count receipt;
its harness used TemporaryDirectory and captured no raw byte outputs. Repeated
runtime attempts remain separate, and their nineteen histories are not added
together. Public edit/dependency
freshness, broad resources/native correspondence, performance and whole-agent
token gates stay separate. Structural metadata checks do not authenticate source
omitted from invented Python objects.
