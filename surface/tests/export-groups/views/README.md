# Readonly exports, one checked group

Normal provider-free `Bytes/view` and `Words/view` programs can export several
public entries together. Scalar entries in the same graph retain their own API
profile. The command validates every selection before publishing any products.

```sh
./surface/vive emit-core-exports surface/tests/export-groups/views/bytes.vive \
  --entry read --entry length --entry flip --bundle --output-dir /tmp/vive-byte-group
core/.lake/build/bin/vive check /tmp/vive-byte-group/exports.vive
```

Omit `--bundle` for standalone products. Both inline and shared call routes
preserve the ordinary entry's API, Core text and source map. Bundle roots use
selection-order names. The manifest's existing `scalar-0` artifact protocol tag
does not replace individual API profiles, and `core_admission: not-run` accurately
leaves backend checking to the consumer. Existing mutable, host, provider, owner
and operation exclusions apply to the entire graph, including unused helpers.

The [contract](CONTRACT.md), [12 manual cases](CASES.json), [six APIs](APIS.json)
and Source fixtures were frozen at `627380c30` before the tool change. Twenty-one
focused new/existing Source tests pass normally and with optimized Python. Four
old scalar manifests and all their products match the prechange capture exactly.

The corrected Linux runtime exits 0 with an inspected passing report: 74 commands,
60 Reference and 120 native observations across inline/shared and GCC O0/O3.
Of these, 28/56 are new group comparisons; 32/64 reuse the CRC client's original
16 lawful/window cases. Repeating the two scalar cases in both carrier families
is not additional independent numerical coverage. Separate products receive real
Core admission; bundled roots run through Reference and a one-translation-unit
native consumer with public C forwarders, independent headers, canaries and
unpublished trap-output sentinels. Twelve executables were retired: 214,544
logical / 221,184 allocated bytes. No Rust outputs were produced.

The initial runtime exits 1 after seven Reference observations and no native
observations: its consumer used `worker_*` instead of Core's required `vive_*`
symbol prefix. Only consumer names changed. Original receipts remain separate;
no frozen answer, API or group admission rule was repaired. Producing provenance
is `ef26553f4` plus captured uncommitted tool/test inputs, not a clean-commit run.

```sh
python3 surface/tests/export-groups/views/runtime.py /tmp/vive-group-runtime \
  --head "$(git rev-parse HEAD)"
```

Run with an unused output path and no concurrent HEAD/compiler/tool changes.
Existing Core source, ABI, runtime and reviewed lock are unchanged. This finite
gate establishes no constant-sharing guarantee, timing/binary-size improvement,
native theorem or minimum whole-agent token result.
[Retained Linux receipts](EVIDENCE.md) and
[independent Darwin application checks](DARWIN.md)
preserve exact original inputs, products and observed records.
