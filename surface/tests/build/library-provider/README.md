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

The corrected native receiver at `85d1edac8` passes with actual child and isolated
supervisor exit 0. Thirteen library/C consumers assert 171 reused calls: sixteen
word-profile assertions, 144 UTF-8 assertions, eight ABA assertions and three
Source-only regression assertions. All 74 command statuses match expectations
(68 zero, four rejection 2, two tool-error 3). The private helper results remain
42 and 44; input/output range guards trap independently.

The provider ABA actor changes an original dependency before real C export,
then restores it. The Source ABA actor changes the original during C compilation.
Both binaries retain frozen behavior. Continuing edits refuse final publication.
Private sibling, absolute/symlink import and C namespace controls also refuse.
Six helper unit methods separately cover staged closure mismatches; these are
not additional independent native histories. Twenty-two focused methods pass
normally and with optimized Python, and 81 units pass.

The first full run exits 1 after twelve successful consumers because it expected
the absolute-import refusal to occur during staging. Core rejects that syntax
earlier; [the correction](CORRECTIONS.md) changes only the receiver diagnostic.
Original receipts remain under `/tmp/vive-provider-build-runtime-404`; the clean
second run is `/tmp/vive-provider-build-runtime-404-second`. Prebuilt Core tool
build provenance remains unknown. No native theorem, performance, deployment or
whole-agent claim follows. All 26 owned ELF outputs were retired after use:
418,424 logical / 450,560 allocated bytes. Immutable retention is in progress.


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
