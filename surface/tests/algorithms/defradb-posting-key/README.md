# Reading an ascending Go posting key

The [decoder](source.vive) reads the posting keys observed
in [two closed Go v1.2.0 stores](../../../../docs/vive/results/defradb-current-postings-20261211.json).
`Found(end, length, id)` identifies the encoded label at `key[9..end]`,
its decoded byte length and the node-local numeric document ID.
An unsupported key returns `Unsupported` with no fields.

This key stores the six-byte label `before` and ID 1.

<!-- vive:run -->
```sh
./vive run surface/tests/algorithms/defradb-posting-key/source.vive inspect hex:642f892f892f892f066265666f726500012f89
```

```json
{"status":"ok","result":{"tag":"Found","payload":[15,6,1]}}
```

This reader accepts collection/index/epoch 1, one ascending nonunique
byte field and a canonical, nonzero document ID from the [Go integer writer](https://github.com/sourcenetwork/defradb/blob/e152b5cab59d80c3e199a38de8231ff64cc35b2a/internal/encoding/int.go).
The field encodes a zero byte as `00 ff` and ends with `00 01`.
A slash inside the field is data. The label can contain arbitrary bytes.
The [Rust storage fixture](../storage-uvarint/README.md) uses a different
integer encoding.

## Replay

The [runner](check.py) checks 66 single keys, [23 pairs](pairs/README.md)
and two deliberately incorrect callers. Choose a new output directory.
The runner copies the four authored files there and tests each client
from source and from a relocated bundle. Reference and O0/O3 native
calls must match the original scalar answers. Native calls also verify
the input bytes and adjacent canaries.

```sh
python3 surface/tests/algorithms/defradb-posting-key/check.py /tmp/postings --cc clang
```

To use the compiler, SDK and runtime headers from an installed wheel,
run the same command in that Python environment with `--installed`
and a fresh directory. The runner saves observation counts for each route
in `report.json`. These tests read saved bytes and synthetic keys.
They do not run a database.

## Earlier observations

The [earlier replay](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/algorithms/defradb-posting-key) used inline and shared lowering.
The checkout at `c2e0c89101` (Lean 4.19.0) and the Linux wheel built at
`5381906282` (CI run `48904732096`) both matched 132 Reference and
264 O0/O3 native observations in Clang 18.1.8.
