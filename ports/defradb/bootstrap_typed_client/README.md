# Live typed collection client

This native program holds a two-row typed collection while it reads standard input. Vive parses each complete request, publishes a new document only after all fields have decoded and copied, and flushes one binary reply before reading the next request. The C adapter supplies fixed buffers and implements three octet I/O calls. EOF releases the collection.

## Version 1

Each request starts with an unsigned one-byte body length (0–255). Its body starts with version 1, an opcode and a local row handle (0 or 1). The four document slots are numbered 0–3. Integer and other field encodings are specified by the [typed-field input library](../bootstrap_typed_input/README.md).

| Opcode | Remaining bytes after the row handle | Effect |
| --- | --- | --- |
| 1 | Zero or more entries | Insert a whole document at an empty handle |
| 2 | One slot byte | Get the field at that slot |
| 3 | Zero or more entries | Replace a whole document at an existing handle |
| 4 | Empty | Delete an existing row |

An entry is one slot byte, one unsigned field-frame length byte, and that many field-frame bytes. Empty documents and missing slots are representable. Duplicate slots refuse the entire request. A request and reply each have their own one-byte length prefix.

The reply body begins with a two-byte big-endian reason. Successful writes and deletes have reason zero and no payload. A successful get appends the original typed field encoding, including its tag. All other replies contain only their reason.

| Reason | Meaning |
| --- | --- |
| 1 | Malformed request, truncated input or malformed supported field |
| 2 | Field frame exceeds 65 bytes |
| 3 | Required allocation or document copy refused |
| 4 | Duplicate or out-of-range write field slot |
| 5 | Unsupported command version |
| 6 | Unknown operation on an in-range row |
| 7 | Missing row or out-of-range row handle |
| 8 | Insert handle occupied |
| 9 | Missing or out-of-range field on get |
| 256 + tag | Unsupported field kind, including float 260, list 261, time 262 and blob 263 |

The client consumes the complete length-delimited body before executing it. A malformed record earns one response and the next record can proceed. EOF partway through a record emits reason 1 and closes the session without applying that record. Each process starts empty.

## Run

Use a built private Core `829cadc5` checkout on x86-64 Linux. The ordinary native C exporter checks the complete session. Only `stdio.vive` receives its foreign-call trust flag.

```sh
sh ports/defradb/bootstrap_typed_client/build.sh /path/to/core /tmp/typed-client-build
python3 -c 'import sys; sys.stdout.buffer.write(bytes.fromhex("08010100020303c3a9 0401020002"))' |
  /tmp/typed-client-build/typed-client | od -An -tx1
```

The two replies are `02 00 00` and `05 00 00 03 c3 a9`. The first inserts “é” at slot 2 on row 0. The second retrieves its UTF-8 bytes. Local row handles, this protocol version, and in-process lifetime belong to this small program.
