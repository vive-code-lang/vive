# Inspect a stored Defra block

`defra-inspect` locates an item in a binary DAG-CBOR file by map key or array index. It reports the item’s offsets in the original file, its type and its decoded value. It checks the entire outer item, including every tagged CID, before reporting a match. A malformed link at the end of a block therefore invalidates an earlier lookup. [Reader](read.vive) · [CLI](main.c)

## Build and try a lookup

Run from the Vive repository root with the [Core toolchain](../../../core/README.md), a C11 compiler and Python 3.

```sh
(cd core && lake build nativeC)
reader=ports/defradb/dag_cbor_read
out=$(mktemp -d)
for entry in read_head item_end map_value array_value embedded_value link_frame; do
  core/.lake/build/bin/nativeC export "$reader/read.vive" "$entry" "vive_cbor_$entry" > "$out/$entry.c" || exit 1
done
cc -O2 -std=c11 -Icore/runtime "$out"/*.c "$reader/main.c" -o "$out/defra-inspect"
python3 "$reader/test_read.py" "$out/defra-inspect"
```

To inspect a document, [create and save the sample blocks](../genesis_block/README.md#create-a-two-field-document) through the end of “Save the blocks for inspection” in the same shell. The second field stores `age` as an LWW integer.

```sh
"$out/defra-inspect" "$blocks/field_b.cbor" .delta .lww .data
"$out/defra-inspect" "$blocks/field_b.cbor" .delta .lww .data @cbor
"$out/defra-inspect" "$blocks/parent.cbor" .links '[0]' .link @42
```

The first lookup yields `bytes` and `181b`. Appending `@cbor` opens that byte string and yields `int` and `27`. The third lookup extracts the first field CID linked by the composite. Use `.heads '[0]' @42` to extract the first predecessor from an update block, or `.delta .counter .nonce` to read a counter nonce.

## Interpret the output

The first three tab-separated columns are byte offsets measured from the start of the file. They mark the item’s start, the first byte after its header and the first byte after the whole item. The last two columns are its type and value. Byte strings, text and CID frames print in hex. Integers print in decimal. Arrays and maps report their element or entry count.

An empty path selects the whole item. `.key` matches a text key by bytes, and `'[index]'` selects a zero-based array element. `@cbor` requires exactly one complete item inside a byte string. `@42` extracts the CID from a tag-42 byte string and must end the path. The [CID parser](../cid_parse/README.md) must consume the full embedded frame. The process exits 1 for an invalid block or path and 2 for a file or usage error. The [fixture](test_read.py) checks exact offsets, malformed siblings, truncated blocks, trailing bytes and invalid embedded items.

The reader walks iteratively. It accepts shortest definite integers, byte and text strings, arrays, maps, CID tags, booleans and null. It refuses floats, indefinite items and overlong encodings. The caller is responsible for UTF-8 validity, key uniqueness and order, schema admission and signatures.

## Rebuild the commit-height index

Add `--lww-history-core core` to the [Rust port](../integration.md#build-the-port) to select the [LWW reader](lww_history.vive) during commit-height backfill. It reads the priority and optional predecessor from an unsigned canonical LWW field block with ASCII field and version names, opaque field bytes and at most one standard DAG-CBOR/SHA-256 CID head.

The [adapter](lww_history.patch) sends other envelopes to `Block::from_dag_cbor`, including composites, Unicode metadata, other CIDs and nonpreferred encodings. If the typed decoder rejects the block, backfill skips it. The database visits every owner and CID pair and writes the priority index in the original transaction.
