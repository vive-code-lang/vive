# Build an unsigned document genesis

`document_genesis` takes an existing collection version and one or two named fields. String and Int produce priority-1 LWW field blocks. An integer counter produces a priority-1 Counter block with nonce zero. Each field carries its own canonical CBOR scalar. It orders the field links by CID text, builds the active composite, and derives the DocID from that composite's CID. All serialization, hashing, link ordering and ID generation run in checked Vive. The command-line caller parses arguments and prints the returned blocks. [Checked document entry](create.vive) · [C interface](genesis_block.h)

From the repository root, use the Core compiler and a C11 compiler.

```sh
core/.lake/build/bin/nativeC export ports/defradb/genesis_block/create.vive \
  document_genesis vive_document_genesis > /tmp/document_genesis.c
cc -std=c11 -O2 -Icore/runtime /tmp/document_genesis.c \
  ports/defradb/genesis_block/main.c -o /tmp/genesis-create
/tmp/genesis-create bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq \
  name string John age int 27
python3 ports/defradb/genesis_block/test_create.py /tmp/genesis-create
```

Each field and parent line contains the binary CID and the exact block bytes in hex. The example produces `bae-03f1335f-0558-5c3d-8f5f-c688330cccc9`. Field lines follow the caller's input order. The parent uses canonical CID-text order regardless of the input order.

Library callers supply disjoint scratch and output spans. The builder uses the first 136 of 208 work bytes as scratch. Bytes 136–171 hold the first field's CID, and bytes 172–207 hold the second when present. The last three return values give the lengths of the field and composite blocks. The identity span uses the 151-byte genesis layout. A failed call can leave intermediate bytes in its output buffers. The caller chooses fields from a known schema and supplies UTF-8 strings and signed 64-bit integers. This operation emits the unsigned initial block set for storage. [Genesis identity layout](../genesis_identity/README.md)

## Update one existing LWW field

`document_update` encodes a changed String or signed 64-bit integer in a field block and links that block in a new active composite. Each new block has its own one-element `heads` array. Supply the old field CID, the old composite CID and the two current clock values. The field uses its previous field priority plus one. The composite uses the document maximum plus one. An update of another field can therefore produce a field at priority 2 and a composite at priority 3. The caller holds the schema version, the validated existing document ID and the currently selected heads. [Checked update](update.vive) · [Runnable two-field history](test_update.py)

The input CIDs must each occupy one complete binary frame. The writer canonicalizes their numeric representation before wrapping each frame in DAG-CBOR tag 42. The original DocID is absent from both serialized blocks. The command checks the supplied ID's spelling and returns that same ID independently of the new parent CID.

```sh
core/.lake/build/bin/nativeC export ports/defradb/genesis_block/update.vive \
  document_update vive_document_update > /tmp/document_update.c
cc -std=c11 -O2 -Icore/runtime /tmp/document_update.c \
  ports/defradb/genesis_block/update_main.c -o /tmp/document-update
python3 ports/defradb/genesis_block/test_update.py /tmp/genesis-create /tmp/document-update
```

Pass the command `VERSION DOCID NAME string|int VALUE FIELD_CID_HEX FIELD_PRIORITY COMPOSITE_CID_HEX DOCUMENT_PRIORITY`. The first scratch result frame at bytes 136–171 is the new field CID. The second at bytes 172–207 is the new composite CID. The two returned lengths give the field and parent body sizes. As with genesis, the caller supplies disjoint scratch and output spans and publishes the result only on success.

The accepted clock domain contains every previous unsigned priority with a representable successor. A previous priority of `UINT64_MAX` refuses the operation. The pinned Rust writer adds one to each maximum with overflow checks enabled in its release profile. The pinned Go writer adds one to its unsigned clock. The maintained example covers ordinary persisted priorities and omits unsigned overflow histories.


## Increment an integer counter

The genesis command accepts the field kind `counter` and a signed 64-bit initial value. Pass `string` or `int` for a sibling LWW field. The two-field genesis uses the existing CID ordering and derives one DocID from the composite.

`document_counter_increment` takes the signed increment, the caller's signed nonce, and the active composite head of an existing document. It encodes the increment as a CBOR integer inside the counter's `data` byte string. It encodes the nonce as a separate signed integer and both priorities as unsigned integers. The identical format applies to P and PN counters. The CRDT layer decides which increments a field admits.

The prior field CID is optional. An empty field head and zero prior field clock produce a priority-1 counter block without a `heads` property. The nonce still comes from the update caller. With a field head, the new field priority is the supplied clock plus one. The composite always links the new field and the previous composite, and advances the document clock by one. A known DocID stays with the document through each update. The library writes the two new frames at bytes 136 and 172 of its 208-byte workspace, and the command echoes the supplied DocID. Failed calls may have written intermediate bytes to the provided buffers.

Build the increment command alongside the genesis command above and replay a captured two-step Rust history.

```sh
core/.lake/build/bin/nativeC export ports/defradb/genesis_block/increment.vive \
  document_counter_increment vive_document_counter_increment > /tmp/counter_increment.c
cc -std=c11 -O2 -Icore/runtime /tmp/counter_increment.c \
  ports/defradb/genesis_block/increment_main.c -o /tmp/counter-increment
python3 ports/defradb/genesis_block/test_increment.py /tmp/genesis-create /tmp/counter-increment
```

Pass `VERSION DOCID NAME DELTA NONCE FIELD_CID_HEX|- FIELD_PRIORITY COMPOSITE_CID_HEX DOCUMENT_PRIORITY`. Use `- 0` for a previously unset field. The caller supplies the update nonce, including an explicit zero when appropriate. These constructors emit unsigned, unencrypted blocks for a single head and one changed field. [Checked counter update](increment.vive) · [C interface](genesis_block.h)

## Delete a document

`document_delete` emits one unsigned composite with deleted status 2 and echoes the existing document ID. Its priority is one greater than the supplied snapshot maximum. Its only links are the previous composite heads. The constructor leaves the existing field blocks intact.

```sh
core/.lake/build/bin/nativeC export ports/defradb/genesis_block/delete.vive \
  document_delete vive_document_delete > /tmp/document_delete.c
cc -std=c11 -O2 -Icore/runtime /tmp/document_delete.c \
  ports/defradb/genesis_block/delete_main.c -o /tmp/document-delete
python3 ports/defradb/genesis_block/test_delete.py /tmp/document-delete
```

Pass `VERSION DOCID MAX_PRIORITY [COMPOSITE_CID_HEX ...]`. The command accepts up to two standard DAG-CBOR/SHA-256 CIDv1 heads. With two heads it sorts their lowercase base32 spellings before writing the `heads` array. An empty head list represents an empty builder snapshot. The original Rust caller takes the maximum over all document heads. The Go caller takes it over the composite heads. These clocks agree in the ordinary create and update fixtures. The caller determines whether a document exists, applies the block, and handles signatures and inherited encryption. [Checked constructor](delete.vive)

### Install the Rust delete writer

```sh
python3 ports/defradb/port.py /path/to/defradb.rs /path/to/output --delete-block-core core
```

The optional writer uses the checked composite bytes and CID in the ordinary Rust delete transaction. It resolves inherited encryption and signs the typed composite first. Signed or encrypted blocks use the original encoder, as do unsupported head layouts. Storage, the head and priority-index writes, and publication still run through the original database transaction. [Rust adapter](native_delete.rs) · [Delete writer](native_delete.patch)
