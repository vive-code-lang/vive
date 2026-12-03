# Live typed collection client

`typed-client` is a native executable that reads length-prefixed requests from stdin and writes binary replies to stdout. The checked Vive session parses commands, owns the rows and chooses the reply. The C adapter supplies buffers, transports frames and synchronizes durable writes. EOF releases the session. For a loopback HTTP interface, use the [document service](../natural_rest_server/README.md). [Session](session.vive) · [Transport](transport.c)

| Invocation | Choose it for |
| --- | --- |
| `typed-client` | A fresh in-memory registry. Local handles address up to two collections with two rows each. |
| `typed-client --journal PATH` | Replayable commands, including local handles, named batch receipts and the two-document natural-ID example. |
| `typed-client --journal PATH --group-commit` | Pipelined commands that can share a data sync. |
| `typed-client --canonical PATH` | Document-ID operations backed by content-addressed blocks, with a cursor over committed creations. See [natural documents](natural-documents.md). |

## Run

From the Vive root on Linux, use the [Core toolchain](../../../core/README.md), Clang, `ar` and Python 3. The build script creates its output directory. The exporter grants foreign calls to `stdio.vive`. [Build script](build.sh)

```sh
(cd core && lake build nativeC)
src=ports/defradb/bootstrap_typed_client
work=$(mktemp -d)
sh "$src/build.sh" "$PWD/core" "$work/build"
client="$work/build/typed-client"
python3 -B "$src/query-example.py" "$client"
```

The example inserts handle 1 before handle 0, then queries by null equality. The output shows handle order and distinguishes explicit null from a missing field.

```text
0 00
1 missing
```

To inspect the wire bytes, insert `é` at slot 2 of row 0 and read it in the same process.

```sh
python3 -c 'import sys; sys.stdout.buffer.write(bytes.fromhex("08010100020303c3a9 0401020002"))' |
  "$client" | od -An -tx1
```

The insert replies `02 00 00`. The get replies `05 00 00 03 c3 a9`, containing the text tag `03` and the two UTF-8 bytes. For any linked example below, run `python3 -B "$src/EXAMPLE.py" "$client"` with the script's filename.

## Version 1

A frame consists of a one-byte body length followed by that many bytes (0–255). A request body begins with version `01` and an opcode. A reply body begins with a two-byte big-endian reason. Zero means success. Refusals normally contain only the reason. The client consumes a complete frame before executing it, so the next request can proceed after a malformed body. EOF midway through a frame emits reason 1 and closes the session before applying that frame.

The table uses decimal opcodes. The byte layouts in the sections below use hex. Each write entry is a slot byte, a one-byte field-frame length, and that many bytes of [tagged field data](../bootstrap_typed_input/README.md). Local field slots are 0–3. Empty documents are valid. Duplicate slots refuse the whole write.

| Opcode | Body after version and opcode | Operation |
| --- | --- | --- |
| 1 | Handle, entries | Insert at a vacant handle |
| 2 | Handle, slot | Read a field, including its tag |
| 3 | Handle, entries | Replace a live row |
| 4 | Handle | Delete a live row and release its handle |
| 5 | Start, projection, limit, predicate | [Scan live rows](#ordered-query) |
| 6 | Count, length-prefixed write bodies | [Batch writes](#atomic-writes) in one collection |
| 7 | Handle, entries | [Patch supplied fields](#patch-a-document) |
| 8 | Count, four slot/kind pairs | [Declare a schema](#declare-nullable-scalar-fields) |
| 9, 11 | Scope | Create (9) or drop (11) a collection |
| 10 | Scope, one complete v1 body | [Address a collection](#address-a-collection) explicitly |
| 12 | Count, length-prefixed scoped writes | [Batch across collections](#write-to-both-collections-atomically) |
| 13 | Same predicate as opcode 5 | Scan live and retained rows |
| 14 | Handle | [Retire a row](#inspect-retained-rows) |
| 15 | Two-byte key, complete v1 opcode 12 body | [Submit a named batch](#reconcile-a-batch-after-a-lost-reply) |
| 16 | Two-byte key | Look up a batch receipt |

The [natural-ID protocol](natural-documents.md) starts at opcode 17. Ordinary successful local writes return reason zero without a payload. Reads return the field, a query page or a receipt as specified below. [Dispatch](session.vive) · [Registry](registry.vive)

| Reason | Local handle failure |
| --- | --- |
| 1 | Malformed request, truncated input or malformed supported field |
| 2 | Field frame exceeds 65 bytes |
| 3 | Allocation or copy refused |
| 4 | Duplicate or out-of-range write slot |
| 5 | Unsupported version |
| 6 | Unknown operation on an in-range row or disallowed batch member |
| 7 | Missing row or out-of-range handle |
| 8 | Insert handle occupied |
| 9 | Missing or out-of-range field on get, or query slot out of range |
| 10 | Unsupported predicate mode |
| 11 | Operand or stored non-null field has the wrong kind |
| 12 | Invalid schema declaration |
| 13 | Declaration or mutation already accepted |
| 14 | Non-null write incompatible with declared slot |
| 15, 16 | Missing or out-of-range scope (15), occupied scope (16) |
| 17, 18 | Receipt key out of range (17), committed key reused with different bytes (18) |
| 256 + tag | Unsupported field kind, including float 260, list 261, time 262 and blob 263 |

## Address a collection

Scope 0 exists initially and receives unscoped requests. Scope 1 starts absent. `01 09 01` creates it. Each scope has its own schema, row handles and field slots. `01 0a SCOPE BODY` runs a schema, data or query request with its version and opcode and without an inner length prefix. For example, `01 0a 01 01 02 00 00` gets field 0 of handle 0 in scope 1. The outer length counts all seven bytes. The reply has the inner command's format. [Two collections](collections-example.py)

`01 0b SCOPE` drops the schema and rows. Dropping scope 0 makes unscoped requests fail until `01 09 00` recreates it. A recreated scope can declare different kinds. Create and drop are top-level commands. Journal replay applies writes, drops and recreations in order. Earlier records remain in the file. [Drop and recreate](drop-example.py)

## Declare nullable scalar fields

Before the first accepted mutation, send `01 08 04 SLOT KIND SLOT KIND SLOT KIND SLOT KIND`. Each slot 0–3 occurs once, in any order. Kinds 1, 2 and 3 respectively select signed integer, Boolean and UTF-8 text. For example, `01 08 04 00 01 01 02 02 03 03 03` declares an integer, a Boolean and two texts. Each slot can be omitted or explicitly null. Without a declaration the collection accepts any supported kind.

Reads and refused writes keep the declaration opportunity open. A successful declaration or data mutation closes it, even if a later delete empties the collection. A declaration must be outside a batch. Replay restores a declaration even when it is the only record in the journal. [Schema example](schema-example.py)

## Patch a document

Opcode 7 replaces only the supplied fields. An omitted field retains its prior state. A supplied null occupies its slot. An empty patch succeeds on a live row. The client copies omitted values into a draft and publishes it once all entries succeed. A duplicate slot, malformed field or allocation failure preserves both resident rows. Insert and replace leave omitted fields absent. [Patch and reopen](patch-example.py)

## Ordered query

`01 05 START PROJECT LIMIT 00` scans live rows from the inclusive start handle. A start past handle 1 yields an empty result. A positive limit counts matches. Zero means unlimited. `01 05 START PROJECT LIMIT 01 FILTER DECLARED OPERAND` requires equality on a filter slot. `DECLARED` is a kind byte (0 null, 1 integer, 2 Boolean, 3 text), and `OPERAND` occupies the rest of the body as a tagged field frame.

A non-null operand must match the declared kind even in an empty collection. When a collection has a schema, the operand must also match that slot's declared kind. Null matches absent and explicit null. A non-null stored value of the wrong kind returns reason 11, discarding any earlier hits.

A successful body contains two zero bytes, one count byte and up to two `HANDLE WIDTH FIELD` entries. Width zero means absent. Width one with field byte `00` means explicit null. Two 64-byte texts produce a 137-byte body. [Query example](query-example.py) · [Checked query](query.vive) · [Scan semantics](../bootstrap_typed_scan/README.md)

## Inspect retained rows

`01 0e HANDLE` retires a live row. It keeps its handle and fields. Ordinary reads and scans hide it. A new insert at its handle returns 8. Replace, patch, physical delete and repeated retirement return 7. Dropping the collection releases all its handles. Use opcode 4 on a live row when you need to free its handle immediately.

Opcode 13 scans both live and retired rows with the opcode 5 arguments. Each hit is `HANDLE DELETED WIDTH FIELD`, with `DELETED` 0 for live or 1 for retired. Two maximum-length texts yield a 139-byte body. Retirement can be a batch member. Staged copies preserve the flag and fields. [Retention example](retained-example.py)

## Atomic writes

`01 06 COUNT` introduces one or more length-prefixed version-1 insert, replace, delete, patch or retire bodies, each carrying its own version, opcode and handle. At most 63 minimal members fit in a 255-byte body. Members run in order on a draft, so a later member can update an earlier insert. A bad length, count mismatch or trailing bytes returns 1. Any refused member rolls back the whole batch. [Single-collection rollback](batch-example.py)

## Write to both collections atomically

`01 0c COUNT` adds a scope byte to each member, after its length and before its complete v1 write body. The length counts the scope and body. Each scope must already exist. Reads, declarations, lifecycle commands and nested batches are ineligible. All affected collections publish together on success. A durable batch appends one record. [Two-collection transfer](transaction-example.py)

## Reconcile a batch after a lost reply

Send `01 0f KEY_U16BE BATCH` with an unused key from 0 through 4,095 and a complete opcode 12 body. Success returns reason zero and the two key bytes. The envelope occupies one record. A refusal leaves the key available.

After reopening, `01 10 KEY_U16BE` returns reason zero and one byte, 0 for absent or 1 for committed. An exact retry returns the original receipt and preserves subsequent edits, including collection drops. Different bytes for a committed key return 18. A key out of range returns 17. Status and exact retries append nothing, even at capacity. Keys belong to one journal or one transient session. [Lost-reply example](receipt-example.py) · [Receipts](receipts.vive)

## Reopen the collection

In the build shell, send the insert and get from the wire example through separate processes.

```sh
python3 -c 'import sys; sys.stdout.buffer.write(bytes.fromhex("08010100020303c3a9"))' |
  "$client" --journal "$work/typed" | od -An -tx1
python3 -c 'import sys; sys.stdout.buffer.write(bytes.fromhex("0401020002"))' |
  "$client" --journal "$work/typed" | od -An -tx1
```

The replies are `02 00 00` and `05 00 00 03 c3 a9`. Each opener holds an exclusive, nonblocking lock and replays accepted requests before stdin. Reads and refusals append nothing. Each mutation, including a batch or scoped write, records its complete envelope and is data-synced before acknowledgement. A crash can retain a write whose reply was lost.

With `--group-commit`, pipelined mutations still occupy independent records. A group shares one sync before replies are released. The server flushes before waiting for more input, including an incomplete next request. A crash may retain a prefix of the group. Use a batch when writes must succeed together. On Linux, run `python3 -B ports/defradb/tests/integration/journal_group.py "$client"` to pause and fail syncs and check ordering and recovery. [Integration check](../tests/integration/journal_group.py)

| Format | Record |
| --- | --- |
| `VIVE-TYPED-JOURNAL 2\n`, new files | 262 bytes. A zero-based u16 big-endian position, a 256-byte command record and a big-endian IEEE CRC-32 of the first 258 bytes. |
| `VIVE-TYPED-JOURNAL 1\n`, existing files | 256-byte command record, appended in place in its original format. |

Both headers are 21 ASCII bytes ending in a newline. A command record holds its one-byte body length, the original body and zero padding. Both formats hold up to 4,096 records. A reader must support every recorded opcode, including nested members. Startup trims a partial tail only after all complete records validate and replay. Invalid positions, checksums or commands stop startup and preserve the file. Loss of a whole aligned suffix requires an independent end position to detect. The [word client](../bootstrap_collections/command_client/README.md#reopen-a-local-word-registry) has its own record format. [Corruption example](journal-record-example.py)

## Publish a journal file

Both clients publish a complete, locked inode without replacing an existing journal. On Linux with `O_TMPFILE`, the initializer links the open descriptor via `/proc/self/fd`. The fallback records the expected name, device and inode in a `user.defradb-journal.*` directory attribute, syncs the directory and moves a prepared staging file into place. A cold opener checks the intent, recovers a matching inode from a reserved `.defradb-journal-*` name when needed, syncs the verified name, clears the intent and syncs again.

Keep the reserved attributes with their directory after interruption. A substituted inode, missing stage, invalid attribute or two occupied staging names can prevent recovery. Long names sharing a truncated prefix can contend for one attribute. The protocol depends on clients respecting those attributes. Every durable opener checks the locked inode at the requested name and syncs its readable parent directory before replay. A failed directory sync ends startup before any reply. [Publication failure example](publication-example.py) · [Shared file operations](../bootstrap_journal/records.c)
