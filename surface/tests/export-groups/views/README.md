# Export read-only views as a group

The [byte reader](byte_reader.vive) and [word reader](word_reader.vive)
each provide an indexed read, a length and a boolean operation. Export
them from one checked graph with the [group command](../README.md).

```sh
scratch=$(mktemp -d)
./vive emit-core-exports surface/tests/export-groups/views/byte_reader.vive \
  --entry read --entry length --entry flip --bundle --output-dir "$scratch/group"
./vive run "$scratch/group/exports.vive" --entry bundle_entry_0 --inputs hex:07ff 1
```

The read returns 255. An absent index refuses. The bundle reexports
the selected public functions in order, so keep the source and its
imports available. Omit `--bundle` for separate Core exports. Each
manifest entry lists its selected API, output path and callable name.

Run `python3 -m unittest surface.tests.component.test_view_export_groups`
from the repository root. Both forms replay the [12 reader cases](CASES.json)
and the [CRC windows](../../algorithms/crc32/CASES.json). The clients also
check the original [selected domains](APIS.json), standalone source maps,
private final selections and changes to an input after planning.

## Earlier qualification

The [contract](CONTRACT.md), reader cases, selected APIs and original
[byte](bytes.vive) and [word](words.vive) sources were frozen at
`627380c30` for the earlier `scalar-0` profile. Its
[Linux receipts](EVIDENCE.md) and [Darwin application checks](DARWIN.md)
record the original tool, source inputs and commands. The Linux record
includes the initial failure caused by the consumer's symbol prefix and
the corrected run with 60 Reference and 120 native observations.
