# DAG-CBOR data-item heads

[`encode(major, value, output)`](encode.vive) writes the shortest header for one CBOR item. The header gives the type and its unsigned argument. The caller writes the payload after the returned byte count.

| Item | `major` | `value` | Header bytes in hex |
| --- | --- | --- | --- |
| Integer 23 | 0 | 23 | `17` |
| Integer −25 | 1 | 24 | `38 18` |
| Byte string of length 256 | 2 | 256 | `59 01 00` |
| CID tag | 6 | 42 | `d8 2a` |

For a negative integer `n`, supply `−1 − n`. Arguments through 23 fit inside the initial byte. Larger arguments occupy 1, 2, 4 or 8 additional bytes in big-endian order. The [C interface](dag_cbor_head.h) accepts major types 0 through 6 and a 64-bit argument. Nine bytes suffice for every supported header. An invalid major type or short destination leaves the output and `written` intact.

## Build the writer

From the Vive repository root, compile the standalone C worker.

```sh
(cd core && lake build nativeC)
out=$(mktemp -d)
core/.lake/build/bin/nativeC export ports/defradb/dag_cbor_head/encode.vive \
  encode vive_dag_cbor_head > "$out/head.c"
cc -std=c11 -O2 -Icore/runtime -c "$out/head.c" -o "$out/head.o"
```

In the [Rust port](../integration.md#build-the-port), `--dag-cbor-head-core core` selects the writer for LWW, counter and composite block headers. Rust orders map keys and writes the field and link payloads. For a complete field, follow the [LWW block writer](../genesis_block/LWW.md). To examine a serialized item, use the [block inspector](../dag_cbor_read/README.md).
