# Natural documents in the checked client

A natural document has a 40-byte public ID derived at creation. Its ID stays fixed as its fields change. Each mutation advances the composite block, which links the current field heads. Deleting the document writes a tombstone and retains its fields and field heads. Reads can request those retained values by ID. [Document operations](natural.vive) · [History construction](natural_history.vive)

| Mode | What persists | Capacity |
| --- | --- | --- |
| `--journal PATH` | A schema binding and replayable commands. The session reconstructs the document histories. | Two natural document identities, including retired ones. The third distinct identity returns reason 19. |
| `--canonical PATH` | Commands and content-addressed field and composite blocks. The session projects the requested document from its committed records. | Up to 4,096 store records, including binding and mutation records. A page can return six creation IDs. |

A binding identifies one collection version and one or two named fields of kind integer, Boolean or text. Each field can be null. The examples below use `type Users { name: String age: Int }`. Names occupy 1–32 bytes and the version is a 59-byte CID string. [Mapping](natural_mapping.vive) · [Store](../natural_blockstore/store.c)

## Create, patch and reopen

From the Vive root on Linux, use the [Core toolchain](../../../core/README.md), Clang, `ar` and Python 3. If you already built the [typed client](README.md#run), reuse its `src` and `client` variables.

```sh
(cd core && lake build nativeC)
src=ports/defradb/bootstrap_typed_client
work=$(mktemp -d)
sh "$src/build.sh" "$PWD/core" "$work/build"
client="$work/build/typed-client"
python3 -B "$src/natural-example.py" "$client"
```

The journal example creates John, age 27, with ID `bae-03f1335f-0558-5c3d-8f5f-c688330cccc9`. It patches his age to −25, reopens the journal, updates both fields, deletes the document and reopens again. It prints the ID, creation root, updated head and tombstone CID. The reads check the two fields’ independent heights and the retained age after deletion. [Example](natural-example.py) · [Request helpers](natural_wire.py)

## Page through the canonical store

In the build shell, run the [page example](canonical-page-example.py).

```sh
python3 -B "$src/canonical-page-example.py" "$client"
```

It binds a schema, creates seven documents, patches one and retires another. The first page returns six IDs with next cursor 7. The next page returns the seventh ID with cursor 10. The retired ID keeps its original position. At cursor 10 the page is empty. At 11 the request is past the committed extent and returns reason 1. The script exits silently on success.

Send the framed body `01 24 CURSOR_U64BE`, starting at cursor zero. The reply contains a zero reason, the next record ordinal as a big-endian u64 and up to six 40-byte IDs. Use the returned cursor until an empty page. The ordinal counts records, so schema bindings, updates and counter records advance it without adding an ID. [Cursor](canonical.vive) · [Record lookup](canonical_transport.c)

## Choose a wire operation

Use the [version-1 framing](README.md#version-1). These opcodes are decimal. The canonical session adds a committed record ordinal to successful binding and mutation replies. [Dispatch](session.vive)

| Opcode | Operation |
| --- | --- |
| 17 | Bind a version and ordered field names and kinds. |
| 18 | Create a document and return its ID and creation root. |
| 19, 26 | Read one field of a live document (19) or include its deleted status and retained value (26). |
| 20, 24, 25 | Patch one field (20), patch several fields in one composite (24), or delete (25). |
| 21 | Read a slice of a creation block. |
| 22, 23 | Read a field or composite head (22) or block slice (23) from the current or previous generation. |
| 27, 28 | In canonical mode, read block bytes by CID (27) or a document head and its ordinal (28). |
| 29, 30 | In canonical mode, read a snapshot at a composite CID (29) or the bound schema command (30). |
| 31–34 | In canonical mode, begin a counted group, stage a creation, commit or abort. |
| 36 | In canonical mode, page through committed creation IDs. |

The canonical file also exposes `pn-seed`, `pn-receive` and `pn-state` as command-line operations on positive-negative counter blocks. Those commands use files for CIDs and block bodies and emit a 357-byte state. See the [argument layouts](../natural_blockstore/counter_command.c) and [receipt contract](../natural_blockstore/store.h). For HTTP and GraphQL, see the [loopback service](../natural_rest_server/README.md).

## Compare cold reads with captured histories

In the build shell, replay the checked client against the pinned witnesses.

```sh
python3 -B "$src/natural-history.py" "$client"
```

```text
23 Go frontiers, 12 matching Rust frontiers, 35 original blocks and 3 tombstones matched.
```

The captures came from Go `a19570c8`, Go `53f0e76a` and Rust `76e33a06`. The Go pins agreed on all 23 recorded document states. Rust agreed on their projected field values and on 12 composite heads. For example, at creation and after setting John's age to −25 twice, Go recorded 3, 5 and 7 history entries, while Rust recorded 3, 5 and 5. The checked client creates fresh field and composite blocks for the repeated patch. The replay compares 35 distinct Go block bodies and three 166-byte tombstones at heights 2, 3 and 4. Full pins, heads and block bytes are in the [captured witnesses](natural-history.json). The [replay script](natural-history.py) uses those retained bytes as its oracle.
