# Unsigned LWW genesis field blocks

The [document constructor](README.md#create-a-two-field-document) uses a last-write-wins (LWW) field block for each initial string or integer. The field block stores the scalar’s encoded bytes, its field name, the collection version ID and the priority. The composite points to that field block by CID.

## Follow the value on the wire

For `age int 27`, the scalar encoder produces `18 1b`. The [field writer](lww.vive) places those two bytes inside a CBOR byte string. Its header is `42`, so the encoded `data` value is `42 18 1b`. With the [block inspector](../dag_cbor_read/README.md), `.delta .lww .data` yields the payload in hex. Appending `@cbor` decodes the integer inside it.

## Call the field writer

Pass the UTF-8 field name and collection version ID, pre-encoded scalar bytes and unsigned 64-bit priority to `genesis_lww`. A normal initial write uses priority 1. The procedure emits a map with one top-level `delta` entry and places the fields of the LWW delta in canonical DAG-CBOR order. It checks the full encoded size before writing. A short buffer preserves its previous contents and the caller’s length word.

The [item writers](items.vive) advance a byte cursor and return the next offset. `cbor_head_at` emits a [shortest header](../dag_cbor_head/README.md) for major types 0–6. `cbor_raw_at` appends raw bytes. `cbor_bytes_at` and `cbor_text_at` include a header. Helpers for the priority, collection version, field name and data check room for each complete key-value pair.
