# Inspect a stored Defra block

Use this bounded reader to inspect stored block bytes. Start with the native example below; it does not replace a complete DAG-CBOR implementation. `defra-inspect` reads a binary block file and selects an item by map key or array index. It checks the entire outer item, including every tagged CID, before returning a result. An invalid later link therefore invalidates a lookup of an earlier field.

```sh
defra-inspect parent.cbor .heads '[0]' @42
defra-inspect parent.cbor .links '[0]' .name
defra-inspect field.cbor .delta .lww .data @cbor
defra-inspect counter.cbor .delta .counter .nonce
```

Each successful invocation prints five tab-separated fields. The first three give the item start, end of its header, and exclusive item end as absolute byte offsets into the file. The last two give the type and value. Text, byte strings and CID frames use hexadecimal. Integers are decimal. Arrays and maps report their element or entry count. `@cbor` opens a byte string containing exactly one complete item. `@42` extracts the binary CID from a tag-42 byte string and must end the path.

The checked reader supports shortest definite integers, byte and text strings, arrays, maps, CID tags, booleans and null. It scans iteratively without a recursion stack. Its map lookup compares key bytes in a document with unique text keys. UTF-8 validity, map-key ordering, schema validation and signature verification belong to the caller that admits a block. Floats and indefinite items are outside this reader. The original Rust typed decoder accepts certain overlong encodings that this reader refuses. The CID payload uses the existing Defra CID reader and must consume the entire tag payload.

Build from the repository root with a checked nativeC and its matching runtime headers.

```sh
reader=ports/defradb/dag_cbor_read
out=$(mktemp -d)
for entry in read_head item_end map_value array_value embedded_value link_frame; do
    core/.lake/build/bin/nativeC export "$reader/read.vive" "$entry" "vive_cbor_$entry" > "$out/$entry.c" || exit 1
done
cc -O2 -std=c11 -Icore/runtime "$out"/*.c "$reader/main.c" -o "$out/defra-inspect"
python3 "$reader/test_read.py" "$out/defra-inspect"
```

## Rebuild the commit-height index

`--lww-history-core` installs the checked reader in the Rust database's commit-height index backfill.

```sh
python3 ports/defradb/port.py /path/to/defradb.rs /path/to/output --lww-history-core core
```

The checked branch reads the priority and optional predecessor directly from an unsigned canonical LWW field block. It accepts ASCII field and version names, opaque field bytes, and at most one standard DAG-CBOR/SHA-256 CID head. Every byte of the recognized envelope belongs to one of its required fields or to that head. Other blocks go through `Block::from_dag_cbor`, including composites, Unicode metadata, other CID formats and nonpreferred encodings. If the original decoder rejects the block, the backfill skips it. The database still visits each owner and CID pair and writes its priority index in the same transaction.
