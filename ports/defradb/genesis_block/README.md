# Build an unsigned document genesis

A genesis is the initial set of blocks for a document. The [constructor](create.vive) takes an existing collection version and one or two named fields. It writes a field block for each value, links the fields from an active composite block, then derives the permanent document ID (DocID) from the composite’s content identifier (CID). Later writes change the head CID while preserving that DocID.

The tools here construct unsigned, unencrypted blocks in memory. The database caller chooses fields from its schema, supplies the current heads and clocks, and owns admission, signatures, encryption and storage. [Inspect a block](../dag_cbor_read/README.md) · [Traverse a history](../dag_history/README.md) · [Use the Rust port](../integration.md#build-the-port)

## Create a two-field document

Run from the Vive repository root with the [Core toolchain](../../../core/README.md) and Clang. The build produces `create`, `update`, `increment` and `delete` in a temporary directory. Keep the shell open for the following examples.

Build the native exporter once with `(cd core && lake build nativeC)`.

<!-- vive:run -->
```sh
src=ports/defradb/genesis_block
blocks=$(mktemp -d)
sh "$src/build.sh" "$PWD/core" "$blocks"
version=bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq
"$blocks/create" "$version" name string John age int 27 > "$blocks/birth"
tail -n 2 "$blocks/birth"
```

```text
cid bafyreietd4zrpryoigrbboqsdlca22rbu2pxgpqpjoxd4nsvlc6gs5guxa
docid bae-03f1335f-0558-5c3d-8f5f-c688330cccc9
```

Use `cat "$blocks/birth"` to see the blocks preceding the two IDs. The `field_a`, `field_b` and `parent` lines each contain a CID frame and a block body, both in hex. The field lines follow the input order. The parent sorts its links by the text of each field CID. Reversing the field arguments swaps the field lines and yields the same parent bytes.

A `string` or `int` field starts as a priority-1 [last-write-wins (LWW) block](LWW.md). A `counter` field starts at priority 1 with nonce zero. The scalar is a UTF-8 string or a signed 64-bit integer encoded in CBOR.

## Save the blocks for inspection

Extract the ID, field CID and composite CID for the subsequent commands. Decode the third column of each block line to get the actual binary files that the inspector, history reader and identity tool consume.

```sh
docid=$(awk '$1 == "docid" {print $2}' "$blocks/birth")
age=$(awk '$1 == "field_b" {print $2}' "$blocks/birth")
parent=$(awk '$1 == "parent" {print $2}' "$blocks/birth")
python3 - "$blocks" <<'PY'
from pathlib import Path
import sys

folder = Path(sys.argv[1])
for line in (folder / "birth").read_text().splitlines()[:3]:
    role, cid, body = line.split()
    (folder / f"{role}.cbor").write_bytes(bytes.fromhex(body))
PY
```

The next three examples each start from this initial snapshot. To chain writes, pass the new head frames and advance the corresponding clocks after each successful command.

## Update one existing LWW field

```sh
"$blocks/update" "$version" "$docid" age int 28 "$age" 1 "$parent" 1
```

[`document_update`](update.vive) writes a new field block and composite, each with one predecessor in `heads`. It increments the field’s previous priority and the document’s maximum priority separately. Updating a different field afterward can therefore produce a priority-2 field and a priority-3 composite. Each predecessor must be a complete binary CID frame in hex. The writer canonicalizes the CID before embedding it with DAG-CBOR tag 42. The CLI validates and echoes the supplied DocID, which lives outside the serialized blocks.

## Increment an integer counter

The [captured counter example](test_increment.py) starts with `label` set and `hits` absent. The first increment supplies `- 0` for the missing field head and its clock.

```sh
counter_version=bafyreiafakx3wvrn5qcnrc4blw4wtlbfe6js7ikcptff55wryfzxqcnlgm
"$blocks/create" "$counter_version" label string late > "$blocks/counter"
counter_id=$(awk '$1 == "docid" {print $2}' "$blocks/counter")
counter_parent=$(awk '$1 == "parent" {print $2}' "$blocks/counter")
"$blocks/increment" "$counter_version" "$counter_id" hits 3 -2745114185480267045 - 0 "$counter_parent" 1
```

[`document_counter_increment`](increment.vive) writes the signed delta as a CBOR integer in the `data` byte string and the supplied signed nonce separately. For an unset field, the new priority is 1 and the field omits `heads`. For an existing field, supply its CID and prior priority. The composite links the new field and the previous composite. Positive-only and signed counters share this encoding. The CRDT layer decides which deltas the field admits.

## Delete a document

```sh
"$blocks/delete" "$version" "$docid" 1 "$parent"
```

[`document_delete`](delete.vive) emits a single composite with status `2` (deleted) and priority one greater than the supplied snapshot maximum. It links up to two previous composite heads, sorted by their lowercase base32 CID text. Each head must be a standard DAG-CBOR/SHA-256 CIDv1. Supplying zero heads represents an empty builder snapshot. Existing field blocks remain available by their CIDs.

The Rust caller takes the maximum across all document heads. The Go caller uses the composite heads. These clocks coincide in the ordinary create and update fixtures. The constructors refuse a prior priority of `UINT64_MAX` because the successor must fit in an unsigned word. The Rust release profile checks overflow, and Go uses unsigned arithmetic. The fixtures cover ordinary persisted clocks.

### Install the Rust delete writer

Add `--delete-block-core core` to the [Rust materializer](../integration.md#build-the-port). The database resolves inherited encryption and signs the typed composite first. For supported unsigned, unencrypted layouts, the [adapter](native_delete.rs) uses the checked bytes and CID. Signed or encrypted blocks and other head layouts use the existing encoder. Storage, head and priority-index changes, and publication follow the [delete transaction](native_delete.patch).

## Call from C

Supply disjoint scratch and output regions as specified by the [C declarations](genesis_block.h). For create, update and increment, the 208-byte workspace contains 136 scratch bytes, then two 36-byte CID slots at offsets 136 and 172. Create uses them for fields in input order and places the parent CID in the [151-byte identity result](../genesis_identity/README.md). Update and increment use the two slots for the changed field and new parent. Delete has a separate frame output. The length words delimit the completed block bodies. Publish only after success because a refused constructor can leave intermediate bytes in the buffers.

## Check the constructors

Run these fixtures against the tools built above. They compare a known genesis and reversed field order, successive LWW updates, two increments of an initially unset counter, and one- and two-head tombstones. Successful checks exit silently.

```sh
python3 ports/defradb/genesis_block/test_create.py "$blocks/create"
python3 ports/defradb/genesis_block/test_update.py "$blocks/create" "$blocks/update"
python3 ports/defradb/genesis_block/test_increment.py "$blocks/create" "$blocks/increment"
python3 ports/defradb/genesis_block/test_delete.py "$blocks/delete"
```
