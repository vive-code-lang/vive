# Native export groups

Package several public Source functions as one Linux library:

```sh
./surface/vive build-lib surface/tests/build/library-group/plain.vive \
  --entries increase flip choose at --output /tmp/vive-group
```

Choose one to eight distinct public names. Each export has a Core-generated
`vive_NAME.h` header and canonical `vive_NAME.api.json`; `vive.h` includes all
selected headers. `libvive.so` and a manifest with ordered entry mapping complete
the bundle, with applicable Vive license/notices. Include any applicable upstream notices with the application. [Generated libraries and binary packages](../../../../docs/licensing.md#generated-libraries-and-binary-packages)

Compile against the generated
headers and inspect result payloads only when `ok` is true. Source Err0 is an
ordinary result, distinct from a trap.

The provider-free group profile uses the existing complete Source-only gates
and named export roots. It rejects mixed `--entry`/`--export-name` and
case-insensitive filename collisions. Explicit Core providers require the
separate [frozen-provider group profile](../library-provider-group/README.md). The original single-entry command, including
frozen provider builds, stays available. Existing destinations remain untouched;
continuing root/dependency edits or backend errors publish no completed bundle.
This is manifest-last publication, not directory atomicity or crash durability.

## Independent packet and current evidence

The [contract](CONTRACT.md), Source/C fixtures and 22 manually authored
assertions were frozen at `8cdac0e74` before production changes. The original
imported module name mismatches its path; [correction](CORRECTIONS.md)
`89518cd9b` fixes only that declaration after actual Source refusal. No expected
value or module admission rule changes. Shapes reuse earlier native-library
controls; new literals are manual, and repeated profiles add no new histories.

Both development bundles and independent generated-header C consumers pass:
sixteen mixed scalar/Bool/Result/readonly-byte calls and six module calls.
Twenty-three affected methods pass normally and with optimized Python. The full
receiver at `577307112` passes with actual child and isolated supervisor exit 0.
Eight inline/shared × O2/Os group bundles assert 88 repeated calls from the
22 manual histories; the old single-entry consumer passes its three reused calls.
The admitted swapped-export control builds successfully, then the unchanged
consumer correctly fails its first assertion with exit 6. All 80 command statuses
match expectations (56 zero, eleven rejection 2, twelve tool-error 3, one expected
6). Twenty-four controls cover selection/visibility, destinations, compiler
failure, root/dependency staleness and wrong mapping. All 20 owned ELF outputs
were retired: 303,952 logical / 327,680 allocated bytes.

Raw receipts: `/tmp/vive-native-group-runtime-405`; immutable retention is linked below. Eight earlier owned smoke outputs were separately retired after their
consumers finished, recovering another 131,072 allocated bytes. No Rust outputs
were made and the shared active Core cache remains intact.
Prebuilt Core build provenance, renderer/CC/platform trust and native refinement
remain separate. No cross-root sharing, compile-speed, deployment-size or
whole-agent token improvement is claimed. Compare performance against the
existing strong one-library control, not several separately packaged libraries.

### Retained Linux multi-entry build receipts

The immutable [private release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
retains `group-native-library-linux-20261114.tar.gz`: 171 outer members / 703,625 bytes
(328,330 compressed), SHA256
`019238866efb7130d81215ec15420c2a96999dc41bd0b87a70b03c6ac92f5765`. One nested archive preserves all104 original
Source/compiler/runtime-header captures with original paths, bytes and modes.
Saved inspection matches104 original Git blobs,12 frozen fixture comparisons and
six actual public APIs to their generated headers/manifests. Raw symlinks remain
uninterpreted metadata; the reader never extracts or follows them.

The `577307112` report and child/supervisor0 sidecars retain80 commands:
56zero,11expected2,12expected3 and one expected6. Eight main bundles repeat
22manual histories across inline/shared and O2/Os, yielding88 asserted calls;
the old scalar consumer separately reuses3. Ten total bundles include the
wrong-entry control: swapping compatible bodies/symbols preserves selected API
metadata but the unchanged frozen C caller fails at assertion line6. It receives
zero successful-call credit. Twenty-four controls retain early refusals,
existing destinations, compiler failure and root/dependency staleness.

Original module admission2/S_IMPORT and its declaration-only correction remain
separate. The earlier pre-group broad suite completes1924 methods/child0 while
retaining its internal git-timeout line; it supplements the partial #404 capture,
not the current group qualification. Original unittest selection discovers0 tests
(Root-reported exit5); corrected discovery reports81 methods OK. Focused normal/-O
logs each report23 methods and existing gates15.

Runtime retirement records20ELF,303,952 logical/327,680 allocated bytes. A separate
owner receipt retires8 smoke ELF across #404/#405,121,304/131,072 bytes, after the
immutable #404 release. Original smoke C-consumer receipts remain included.
Upload, fresh download, exact bytes/modes/hashes, isolated standard restore and
optimized saved inspection exit0, with no target rerun.
[Compact summary](../../../../docs/research/results/group-native-library-linux.json).

```sh
python3 scripts/artifacts.py restore group-native-library-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/group-native-library-linux-20261114/review_saved.py \
  .research-cache/evidence/pattern-in-scope/group-native-library-linux-20261114
```

Run from the repository root so the reader can inspect retained Git objects.
Exact prebuilt hashes do not establish build provenance. No cross-root sharing,
native theorem, performance/deployment or whole-agent result follows. Shared
Core/tool caches and original raw captures remain untouched; retention generated
no Rust outputs.

The original #405 receiver retains its Source-only provider refusal. Its saved
qualification belongs to `577307112`; S-BUILD-005 explicitly adopts that one
applicability control in the new provider-group receiver, preserving old receipts.
