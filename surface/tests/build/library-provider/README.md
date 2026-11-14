# Native builds from frozen providers

The provider-aware `build-lib` mode uses captured Source and Core files in a
private staged tree. It keeps Core's generated value-root header, normal Source
contracts and the Source-only export-group default.

```sh
./surface/vive build-lib source.vive --entry run --output /tmp/new-library \
  --core-library provider/root.vive --core-query compiled --lake /absolute/path/to/lake
```

Both original and staged Source are checked. The builder requires equal public
Source APIs and exact admitted ordinary call plans. Core reloads the staged
provider and verifies its complete mapped closure. Files remain separate so two
private helpers with the same name retain different scopes. All generated code
reads staged files; original freshness checks still refuse continuing edits before
the final manifest. An original A→B→A edit cannot substitute B into that staged
input. No custom Core import parser or metadata-string normalization is used.

This first profile admits relative regular provider imports and ordinary
word/scalar-outcome bindings with exact retained readonly Bytes/Words inputs.
Owning, host, mutable, stored Core variants, private operations, foreign/assembly
trust and native record entries remain excluded. Unsupported absolute/symlink
relocation refuses. Ordinary Source-only builds remain available unchanged.

## Development checkpoint

The [frozen packet](CONTRACT.md) at `b3f1579bb` preserves four literal C calls and
private-scope/ABA/freshness controls. Its initial plain numeric prototype was
invalid under existing Source rules; [the correction](CORRECTIONS.md) at
`edbe6f2b9` uses explicit `Result[N,Error]` and leaves expected values unchanged.
The stronger pre-export provider ABA control is frozen at `133cc812d`.

The first actual private-helper build and independent C caller pass: results42
and44, output-range trap at30, input-range trap at101. A staged std.utf8 build and
three reused C checks also pass, including ordinary truncation/error0. These are
development probes, not the complete qualification. Six staging unit methods,
four provider-gate methods and existing boundary controls pass; the full receiver
is ready and remains pending until its report/actual exit are inspected.

```sh
python3 -B surface/tests/build/library-provider/check.py /tmp/vive-provider-build-check \
  --revision "$(git rev-parse HEAD)" --lake /absolute/path/to/lake
```

The receiver reuses the33 validation, six window and33 Boolean histories from
prior UTF8 gates. It adds no new UTF8 numerical holdouts. It captures selected
sources, exact tool bytes, artifact manifests and assertions; prebuilt executable
provenance stays separate from checked provider-source provenance. No Core
operation, ABI/default change, native theorem, performance/deployment-size result
or whole-agent token gain follows from staging.
