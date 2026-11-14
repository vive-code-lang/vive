# Native export groups

Package several public Source functions as one Linux library:

```sh
./surface/vive build-lib surface/tests/build/library-group/plain.vive \
  --entries increase flip choose at --output /tmp/vive-group
```

Choose one to eight distinct public names. Each export has a Core-generated
`vive_NAME.h` header and canonical `vive_NAME.api.json`; `vive.h` includes all
selected headers. `libvive.so` and a manifest with ordered entry mapping complete
the bundle, with applicable Vive license/notices. Compile against the generated
headers and inspect result payloads only when `ok` is true. Source Err0 is an
ordinary result, distinct from a trap.

Group mode uses the existing complete Source-only gates and named export roots.
It rejects mixed `--entry`/`--export-name`, case-insensitive filename collisions
and explicit Core providers. The original single-entry command, including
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

Raw receipts: `/tmp/vive-native-group-runtime-405`; immutable retention is in
progress. Eight earlier owned smoke outputs were separately retired after their
consumers finished, recovering another 131,072 allocated bytes. No Rust outputs
were made and the shared active Core cache remains intact.
Prebuilt Core build provenance, renderer/CC/platform trust and native refinement
remain separate. No cross-root sharing, compile-speed, deployment-size or
whole-agent token improvement is claimed. Compare performance against the
existing strong one-library control, not several separately packaged libraries.
