# Checked exports, one request

`emit-core-exports` checks one complete pure Surface source graph and emits up to
eight public scalar/copyable entries or normal readonly Bytes/Words entries. Each entry keeps the existing callable
Core, API and source map. Inline and shared call strategies are supported.

```sh
./surface/vive emit-core-exports surface/tests/export-groups/program.vive \
  --entry square --entry classify --output-dir /tmp/vive-exports
core/.lake/build/bin/vive check /tmp/vive-exports/0-square.vive
core/.lake/build/bin/nativeC export /tmp/vive-exports/0-square.vive \
  surface_export vive_square > /tmp/vive-square.c
```

Choose an output directory that does not exist. The Source command needs Python
and Git; the later backend commands need the [built Core tools](../../../core/README.md).
Core providers, owners, operation units, mutable and host carriers remain excluded.
[Normal readonly groups](views/README.md) use exact builtin Bytes/view or
Words/view authority; the internal byte experiment keeps its separate evidence.

## One library, several entries

Add `--bundle` to generate distinct named Core roots and one importing module:

```sh
./surface/vive emit-core-exports surface/tests/export-groups/program.vive \
  --entry square --entry classify --bundle --output-dir /tmp/vive-bundle
core/.lake/build/bin/vive check /tmp/vive-bundle/exports.vive
core/.lake/build/bin/nativeC export-many /tmp/vive-bundle/exports.vive \
  /tmp/vive-bundle/c bundle_entry_0 vive_square bundle_entry_1 vive_classify
clang -std=c11 -O2 -fPIC -shared -I core/runtime \
  /tmp/vive-bundle/c/vive_square.c /tmp/vive-bundle/c/vive_classify.c \
  -o /tmp/libvive-example.so
```

The manifest maps each Surface entry to its indexed Core root in selection order.
`core_module:exports.vive` appears only with this option. The consumer chooses
distinct C symbols; the existing Boolean status and pointer-output ABI stays the
same. Named shared helpers remain private to their module. Core admission and
native compilation remain explicit later steps. This is ordinary multi-entry
packaging; it does not establish a faster compiler or smaller application.

## Products and completion

| Product | Meaning |
| --- | --- |
| `0-square.vive` | Ordinary typed Core with entry `surface_export` |
| `0-square.map.json` | The same source locations as a single export |
| `manifest.json` | Entry paths, closed APIs, selected strategy and opaque checked source-scope revision |

The success response is concise; the manifest retains the full per-entry
contracts. `core_admission:not-run` means exactly that: emission has checked
Surface, and the backend must still admit and compile the generated Core.
Source input order, domain guards, Result tags and trap nonpublication are
unchanged. An ordinary Result Err is a successful value; a modeled trap returns
false without publishing host output words.

All selections validate before output reservation. Existing files, empty or
occupied directories and symlinks refuse without replacement. Source bytes and
logical import targets are checked again before the complete manifest appears.
A crash may leave an incomplete directory; a missing completed manifest is not
success, and a later request refuses to overwrite it. Source revisions cover
private bodies and imported source, not just public signatures. There is no
cross-request source/provider cache.

## Qualified behavior

The [frozen corpus](PLAN.md) precedes implementation. Existing single exports
at `2f2a8d55` qualify 76 Reference / 228 native observations. Unregistered group
receiver `aeaa987e` then preserves all 16 original Core/C/API/map products and
passes the same literal cases. Actual normal receiver `c142b239`, tools
`dc155782` (Core C80), repeats those checks through `./surface/vive`:

- Eight groups over scalar, Bool, Result, traps, bounded modules and changed
  root/private dependency bodies; 16 actual Core admissions.
- 76 Reference / 228 native observations at O0/O2/fatal ASan/UBSan.
- 16 actual normal CLI refusals with unchanged sources and preserved outputs.
- Eleven focused source/publication tests, including late edits, root/import
  retargets, spaced paths outside the repository and an abrupt process exit.

The full Surface suite passes 900 tests at the normal-admission checkpoint.
These are finite fixtures and exact-artifact checks, not a compiler/native
refinement theorem. The failed first launcher runs remain private failed logs;
the retained normal receipts come from the fixed launcher.

[Single controls](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/single-baseline.json) ·
[Candidate flow](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/candidate.json) ·
[Normal flow](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/normal.json) ·
[Normal refusals](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/normal-refusals.json) ·
[S-EXPORT-002](../../spec/SPEC.md#s-export-002)

The [public cost study](COSTS.md) retains normal-command improvements and the
small, mixed effect of import cleanup. It is separate from the earlier internal
byte study and does not establish whole-agent minimum 2x savings. Next examine
backend/export/link launches with matched named-export controls. Provider support
requires a separate immutable source/dependency boundary through backend admission.

## Bundle qualification

The existing named-export control (`07e963a5`) predates the producer. Internal
`e7f21ddb` and actual normal `14391616` both preserve all eighteen original Core/C
products and APIs/maps across ten groups. Each passes 86 Reference / 258 native
observations, eleven duplicate/private-helper refusals and admitted wrong-entry
detection. Normal CLI additionally passes all sixteen refusal cases, preserving
sources and existing destinations. All 914 Surface units pass, including both new normal-evidence groups. This does not broaden the pure profile.

[Existing named control](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/named-bundle-control.json) ·
[Internal bundle](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/bundle-candidate.json) ·
[Actual normal bundle](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/bundle-normal.json) ·
[Bundle CLI refusals](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/bundle-normal-refusals.json)

The [matched backend cost protocol](BACKEND_COST_PLAN.md) compares separate C
exports and `export-many` under this same Source completion contract and
one-library goal. The [results](BACKEND_COSTS.md) retain small, mixed full-workflow
gains and unchanged complete library sizes.
