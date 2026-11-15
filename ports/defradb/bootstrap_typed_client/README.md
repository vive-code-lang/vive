# Live typed collection client

Use this guide to build and operate the bounded binary collection client. Start with the native build command, choose the protocol version your caller uses, and enable the journal when writes must survive restart. For HTTP, use the separate [REST server](../natural_rest_server/README.md).

The natural-ID example declares a mapped schema, creates a document, patches it by its creation ID and reopens the journal after deletion. It supports two retained documents and up to two integer or string fields. [Run the example and replay the original histories](natural-documents.md)

This native program owns two collection slots with room for two rows each. Vive parses each complete request, publishes a new document only after all fields have decoded and copied, and flushes one binary reply before reading the next request. The C adapter supplies fixed buffers and transports records. EOF releases the registry.

Use `--journal PATH --group-commit` when the client pipelines requests. The server writes each accepted mutation in order and data-syncs the group before releasing its replies. It flushes before waiting for more input, even if the next request is incomplete. A client sending one request at a time still receives a durable reply for each write. Each journal record replays independently. A crash can retain a prefix whose replies had not reached the caller.

On Linux, run the [group commit integration check](../tests/integration/journal_group.py) with the built `typed-client`. It pauses and fails the sync, then checks response ordering and recovery.

## Run

Use a built private Core `829cadc5` checkout on x86-64 Linux. The ordinary native C exporter checks the complete session. Only `stdio.vive` receives its foreign-call trust flag.

```sh
sh ports/defradb/bootstrap_typed_client/build.sh /path/to/core /tmp/typed-client-build
python3 -c 'import sys; sys.stdout.buffer.write(bytes.fromhex("08010100020303c3a9 0401020002"))' |
  /tmp/typed-client-build/typed-client | od -An -tx1
```

The two replies are `02 00 00` and `05 00 00 03 c3 a9`. The first inserts “é” at slot 2 on row 0. The second retrieves its UTF-8 bytes. Local row handles, this protocol version, and in-process lifetime belong to this small program.

## Version 1

Each request starts with an unsigned one-byte body length (0–255). Its body starts with version 1 and an opcode. The next byte selects a local row handle (0 or 1), a query start handle, a batch member count or a schema field count. The four document slots are numbered 0–3. Integer and other field encodings are specified by the [typed-field input library](../bootstrap_typed_input/README.md).

| Opcode | Remaining bytes after the third byte | Effect |
| --- | --- | --- |
| 1 | Zero or more entries | Insert a whole document at an empty handle |
| 2 | One slot byte | Get the field at that slot |
| 3 | Zero or more entries | Replace a whole document at an existing handle |
| 4 | Empty | Delete an existing row |
| 5 | Query specification below | Read matching local handles and one projected field |
| 6 | Length-prefixed write bodies | Apply the counted writes atomically |
| 7 | Zero or more entries | Patch supplied fields on an existing row |
| 8 | Four slot/kind pairs | Declare the scalar schema before any accepted write |
| 9 | Empty | Create an empty collection at the third-byte scope |
| 10 | One complete v1 schema, data or query body | Run the body in the third-byte scope |
| 11 | Empty | Drop the collection at the third-byte scope |
| 12 | Length-prefixed scope and write bodies | Apply the counted writes across collections atomically |

An entry is one slot byte, one unsigned field-frame length byte, and that many field-frame bytes. Empty documents and missing slots are representable. Duplicate slots refuse the entire request. A request and reply each have their own one-byte length prefix.

The reply body begins with a two-byte big-endian reason. Successful writes and deletes have reason zero and no payload. A successful get appends the original typed field encoding, including its tag. A successful query appends its ordered result. Refused operations contain only their reason.

| Reason | Meaning |
| --- | --- |
| 1 | Malformed request, truncated input or malformed supported field |
| 2 | Field frame exceeds 65 bytes |
| 3 | Required allocation or document copy refused |
| 4 | Duplicate or out-of-range write field slot |
| 5 | Unsupported command version |
| 6 | Unknown operation on an in-range row or schema declaration inside a batch |
| 7 | Missing row or out-of-range row handle |
| 8 | Insert handle occupied |
| 9 | Missing or out-of-range field on get, or out-of-range query slot |
| 10 | Unsupported query predicate mode |
| 11 | Wrong query operand type or incompatible non-null stored field |
| 12 | Invalid schema declaration |
| 13 | The collection has already accepted a declaration or a data mutation |
| 14 | A non-null write field has a different kind from its declared slot |
| 15 | Collection scope missing or out of range |
| 16 | Collection scope already occupied |
| 256 + tag | Unsupported field kind, including float 260, list 261, time 262 and blob 263 |

The client consumes the complete length-delimited body before executing it. A malformed record earns one response and the next record can proceed. EOF partway through a record emits reason 1 and closes the session without applying that record. Each no-argument process starts empty.

## Address a collection

Scope 0 exists at startup and receives ordinary v1 requests. Scope 1 starts absent. `01 09 01` creates it. A duplicate creation, including creation of scope 0, returns reason 16. Each scope has its own declaration and its own local row and field handles.

`01 0b SCOPE` drops that local collection, including its declaration and every resident row and field. Both scope handles follow this rule. After dropping scope 0, an ordinary v1 request reports a missing collection until `01 09 00` recreates it. A repeated drop or out-of-range handle returns reason 15. A fresh collection can declare different kinds. Creation and drop are top-level commands and cannot be included in a collection's write batch.

With a journal, a successful drop appends one complete record before the reply. Replay applies the earlier writes, the drop and any later recreation in order. Prior record bytes remain in the journal. The [drop example](drop-example.py) reopens an empty handle, creates a fresh schema and retrieves an unchanged sibling row.

To address either scope explicitly, send `01 0a SCOPE` followed by the complete inherited request body without an inner length prefix. For example, `01 0a 01 01 02 00 00` gets field 0 of row 0 in scope 1. The outer one-byte length includes all three prefix bytes. The reply uses the same format as the inner command. Missing scopes return reason 15. An inner batch belongs to one scope and only accepts data mutations. It cannot create or select further collections.

An equality query checks its non-null operand against the addressed collection's declared slot kind before scanning. A mismatch returns reason 11 even when the collection has no rows. A null operand is permitted for every declared kind. Both ways of addressing collection 0 use its declaration. A collection without a declaration uses the kind supplied in the query. Run the [two-collection example](collections-example.py) to read the same row and field handles as different types after reopening.

## Declare nullable scalar fields

A new collection accepts `01 08 04 SLOT KIND SLOT KIND SLOT KIND SLOT KIND`. Each slot 0–3 must occur once, in any order. Kinds are 1 (signed integer), 2 (Boolean) and 3 (UTF-8 text). For example, `01 08 04 00 01 01 02 02 03 03 03` declares an integer, a Boolean and two text fields. Each slot may be omitted or explicitly set to null. Insert and replace leave omitted fields absent. Patch retains them.

A declaration is optional. Without one, the existing collection continues accepting fields of any supported kind. A successful declaration or data mutation closes the opportunity to declare, even if all rows are subsequently deleted. Reads and refused writes leave it open. The declaration cannot appear inside a batch. This local protocol supports one declaration and applies it to both row handles.

With `--journal`, an accepted declaration is a complete record, data-synced before acknowledgement. Reopening applies that declaration before later writes. A newly declared collection can reopen while still empty. A reader that lacks opcode 8 refuses such a journal. Within a compatible file format, an earlier reader can reopen a schema-less journal containing only opcodes it supports.

The [schema example](schema-example.py) declares the four slots, rejects an invalid second batch member and retrieves the first row’s unchanged value after reopening.

## Patch a document

Opcode 7 uses the same entries as insert and replace. Supplied fields take their new values. Omitted fields retain their values or remain absent. A supplied null occupies its slot. An empty patch succeeds on an existing row. Duplicate slots or a malformed field refuse the complete patch. The client decodes the supplied entries and copies omitted fields into a draft before publishing it. A failed allocation leaves both live rows unchanged.

Run the [patch example](patch-example.py) with the built executable. It changes an integer and sets a field to null, then reopens the journal to retrieve both changes and an omitted text field.

## Atomic writes

A batch body starts with `01 06 count`. Each member begins with a one-byte length followed by one complete version-1 insert, replace, delete or patch body, including its version, opcode and row handle. A batch contains at least one write. The outer 255-byte body limit fits at most 63 minimal members. All bytes must belong to the declared members.

Writes run in order, so an update can refer to a row inserted earlier in the batch. A refused member returns its ordinary reason and leaves both live rows unchanged. A bad length, a count mismatch or trailing bytes returns reason 1. A failed allocation returns reason 3. Reads and further batches are not valid members.

Run the [batch example](batch-example.py) with the executable built below. It seeds two rows, attempts an update followed by an occupied insert, checks that both previous values survived, then commits a retry and reads the result from a fresh process.

## Write to both collections atomically

Opcode 12 starts with `01 0c COUNT`. Each of its members consists of a one-byte length, a scope byte, and a complete v1 insert, replace, delete or patch body. The length counts the scope and the entire body. Use at least one member. Every addressed collection must already exist. Reads, schema changes, collection lifecycle commands and nested batches cannot occur inside this request.

Members execute in order on independent copies of the collections. A later member can update a row inserted earlier in the same batch. When any member fails, the reply gives its ordinary reason and all collections keep their prior values. A successful durable batch appends the original request as one record before replying. The [two-collection transaction example](transaction-example.py) transfers values, refuses a partial update and reads both results after reopening.

## Reopen the collection

Pass `--journal PATH` to reopen created collections, schema declarations and accepted writes across processes. A scoped write or declaration stores its complete envelope as one record. Scoped reads, queries and refusals append nothing. Without arguments the executable keeps its transient session behavior. A writer holds an exclusive nonblocking inode lock until it exits. A fresh reader first applies every complete stored request through the same checked registry and collection code and only then reads standard input.

```sh
dir=$(mktemp -d)
python3 -c 'import sys; sys.stdout.buffer.write(bytes.fromhex("08010100020303c3a9"))' |
  /tmp/typed-client-build/typed-client --journal "$dir/typed" | od -An -tx1
python3 -c 'import sys; sys.stdout.buffer.write(bytes.fromhex("0401020002"))' |
  /tmp/typed-client-build/typed-client --journal "$dir/typed" | od -An -tx1
```

These separate processes return `02 00 00` and `05 00 00 03 c3 a9`. The write response is sent after the command’s record has been written and data-synced. An accepted direct patch or batch appends its original body as one fixed record. Reopening applies that record through the same checked mutation code. A reader that lacks an opcode rejects a journal containing that operation, including a patch nested in a batch. GETs, queries and refused commands append nothing. A complete mutation can survive an interrupted acknowledgement.

New files begin with the 21 ASCII bytes `VIVE-TYPED-JOURNAL 2\n`, where `\n` denotes one newline. Each 262-byte record contains its zero-based position as a big-endian unsigned 16-bit integer, the full 256-byte command record, and a big-endian IEEE CRC-32 of those first 258 bytes. The command record starts with a one-byte body length, followed by that many original request bytes and zero padding. All 255 body bytes are available. The reader checks each position and checksum before applying its command. A position mismatch, checksum mismatch or invalid complete command stops startup and preserves the file, including any following partial tail. The [journal example](journal-record-example.py) exercises both checks.

The same reader opens existing `VIVE-TYPED-JOURNAL 1\n` files and appends their original 256-byte command records in place. An older reader can still consume those records if it supports their commands. Both versions allow at most 4,096 accepted records. A partial final record is trimmed only after the preceding complete records pass their checks and replay. Detecting the loss of a whole aligned suffix would require an independently persisted end position. The word client keeps its own header and record encoding.

Both clients publish a complete, locked inode without replacing an existing journal. On Linux filesystems with `O_TMPFILE`, the initializer links its open descriptor via `/proc/self/fd`. On other filesystems it records the expected journal name, device and inode in a `user.defradb-journal.*` attribute on the journal directory, syncs the directory, and moves a prepared staging file without replacing the target. Every durable reader checks a pending attribute before serving requests. A matching reader syncs the verified name before clearing the intent and syncs the directory again.

A normal open leaves one writable journal name. If a creator dies before the move, the next opener can recover the matching inode from either of two reserved `.defradb-journal-*` names. A substituted file can physically appear at the requested name during the move. Clients using this protocol refuse it and preserve the pending intent. A missing matching stage, an invalid reserved attribute, or two occupied staging names can cause a refusal. Long names with a shared truncated prefix can contend for one attribute. Keep reserved attributes with the directory when handling an interrupted journal. Older clients and direct changes to these attributes fall outside this protection.

On every durable open the client checks that the journal name still identifies the locked inode, then syncs its containing directory before replay or stdin. This lets a cold process finish publication if an earlier creator exited after linking the file. The directory must be readable and support `fsync`. If the sync fails, the opener exits before answering a request. After a successful open, each new mutation still data-syncs its record before acknowledgement. [Run the Linux publication failure example](publication-example.py).

## Ordered query

Opcode 5 treats its third body byte as an inclusive start handle. The complete all-row body is `01 05 START PROJECT LIMIT 00`. Start may be any byte. A start past the two local handles returns no rows. Valid projection and filter slots are 0–3. Limit zero means unlimited; a positive limit counts matched rows.

An equality body is `01 05 START PROJECT LIMIT 01 FILTER DECLARED OPERAND`. The final operand occupies the remaining bytes and uses the same [typed field frame](../bootstrap_typed_input/README.md) as a write. The one-byte declared scalar kind is 0 for null, 1 for signed integer, 2 for Boolean or 3 for text. The checked scanner rejects a non-null operand of the wrong declared kind before scanning, even when the collection is empty. An occupied incompatible non-null field returns reason 11 when encountered. The reply contains only the reason if that error occurs after an earlier hit. Null equality selects both absent slots and occupied nulls.

The success body is two zero reason bytes, a one-byte result count and one entry per matching row. Each entry has its local handle, the one-byte field-frame width and that many field bytes. Width zero means the selected field is absent. A stored null has width one and field byte `00`. At most two rows are returned. Two 64-byte text payloads fit in one 137-byte reply body. The existing one-byte outer length includes the whole body.

Run the [query example](query-example.py) after building.

```sh
python3 ports/defradb/bootstrap_typed_client/query-example.py /tmp/typed-client-build/typed-client
```

The example inserts the higher handle first and queries two nullable slots. It prints `0 00` for the occupied null and `1 missing` for the absent slot. Queries through `--journal` read the same live registry after replay and append no journal records. [Checked command](query.vive) · [Underlying typed scan](../bootstrap_typed_scan/scan.vive)

## Inspect retained rows

Opcode 14 accepts `01 0e HANDLE` and retires one live row. Its collection keeps the last field values and the occupied slot. Ordinary GET and query 5 hide it. A well-formed insert into the same slot returns 8, and replacement, patch, physical delete and another retirement return 7. A different vacant handle can hold another row. Dropping the collection releases all its rows. Opcode 4 still physically removes a live row and permits numeric handle reuse. These handles name two slots in a local collection. Defra document identities and commit CIDs have their own lifetimes.

Opcode 13 takes the same `START PROJECT LIMIT MODE [KEY TAG OPERAND]` arguments as query 5. It applies the same equality, null, ordering and limit rules across both live and retired rows. Each hit becomes `HANDLE DELETED WIDTH FIELD`, where `DELETED` is 0 for live and 1 for retired. An unoccupied handle emits no row. An absent projected field has width 0 and an explicit null has width 1 and tag 0. Two 64-byte UTF-8 values yield the largest response body of 139 bytes.

Retirement is a write on the ordinary or explicitly selected collection and can join a single-collection or cross-collection write batch. The staged copies preserve both the deleted flag and the owned field values. A committed standalone retirement uses its own journal record. A successful batch still records one complete request. Inclusive queries are read-only. [Runnable example](retained-example.py) · [Collection storage](../bootstrap_typed_collection/collection.vive)

## Reconcile a batch after a lost reply

Give a cross-collection batch a journal-local key when its acknowledgement may be lost. Send opcode 15 as `01 0f KEY_U16BE BATCH`, where `BATCH` is the complete opcode 12 request, including its version. Choose an unused key from 0 through 4,095. Success returns a four-byte body containing zero reason and the same two key bytes. The accepted envelope occupies one journal record. A refused batch leaves the key available.

Send `01 10 KEY_U16BE` after reopening the journal. Success returns zero reason and one byte, 0 if the batch was absent or 1 if it committed. Submitting the original bytes under the same key returns the original receipt and preserves later edits, even after a collection is dropped. Submitting different bytes under a committed key returns reason 18. An out-of-range key returns 17. Status and exact retries use no additional journal records, including when the journal is full. Both opcodes are top-level requests.

The journal’s exclusive writer lock orders these observations. The key is local to that file, or to one process in transient mode. A reader that predates opcode 15 refuses a file containing an accepted named batch. [Runnable example](receipt-example.py)
