# Read an ascending Go posting key in Surface

The [checked reader](source.vive) consumes bytes like those actually observed
in [two closed Go v1.2.0 stores](../../../../docs/vive/results/defradb-current-postings-20261211.json).
`Found(end, length, id)` locates the encoded label at `key[9..end]`, reports
its decoded byte length, and returns the node-local numeric document ID. The
input is borrowed. The function returns offsets, not an escaping byte view.
`Unsupported` publishes no partial label or ID. It is an ordinary sum result,
not a database error, a missing document, or a failed Core call.

This projection recognizes collection/index/epoch 1, one ascending nonunique
byte field, and a canonical nonzero ascending document ID. It recognizes the
writer's `00 ff` escape and `00 01` terminator; a slash in the field is data.
It does not validate UTF-8, scan a store, infer a literal document ID, or
implement other field types or sort orders. Noncanonical integers are outside
this profile even if another decoder would accept them. The [Go integer writer](https://github.com/sourcenetwork/defradb/blob/e152b5cab59d80c3e199a38de8231ff64cc35b2a/internal/encoding/int.go)
is not the pinned Rust storage codec in the [earlier fixture](../storage-uvarint/README.md).

## Replay

On Linux with Clang, choose a built Core checkout with its pinned Lake or the
extracted wheel compiler from a checkout with matching native runtime headers:

```sh
python3 -B surface/tests/algorithms/defradb-posting-key/check.py \
  --tools-core "$tools/core" --lake "$lake" --cc clang
python3 -B surface/tests/algorithms/defradb-posting-key/check.py \
  --wheel-compiler "$compiler" --cc clang
```

The [66 cases](check.py) include the three stock rows; empty, escaped and
binary fields; canonical ID widths through `2^64-1`; every proper prefix of
a valid long key; and wrong namespace, framing and integer forms. Both
inline and shared lowering were independently admitted. Each replay exited
0 with 132 Core Reference outcomes and 264 native O0/O3 observations,
including unchanged input bytes and adjacent canaries in native execution.
The checkout replay used tools from `c2e0c89101`, Lean 4.19.0; the current
Linux wheel came from `5381906282` (CI run `48904732096`), with Clang 18.1.8.
This exercises Vive on release-derived bytes, not Vive database parity.
