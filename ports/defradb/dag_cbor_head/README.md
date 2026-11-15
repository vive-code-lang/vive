# DAG-CBOR data-item heads

Use this encoder for a DAG-CBOR item prefix. The caller remains responsible for the item payload and enclosing block structure. `encode(major, value, output)` writes the shortest CBOR head for a major type from 0 through 6 and an unsigned 64-bit argument. It returns the number of bytes written. Arguments 0–23 fit in the first byte. Larger arguments use one, two, four or eight big-endian bytes after the initial byte. For major type 1, the caller supplies the encoded magnitude `−1 − n`. For a CID tag, supply major 6 and value 42 to get `d8 2a`.

The largest head is nine bytes. An invalid major type or a short destination leaves the output bytes and the caller’s result word unchanged. No string contents, array entries, map entries or tag arguments follow the head in this operation. [Native signature](dag_cbor_head.h)

With the checked Core compiler built, emit the C function from the repository root.

```sh
core/.lake/build/bin/nativeC export ports/defradb/dag_cbor_head/encode.vive \
  encode vive_dag_cbor_head > dag_cbor_head.c
```
