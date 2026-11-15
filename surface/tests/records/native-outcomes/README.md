# Callable record-bearing outcome producers

The bounded producer profile exports pure public functions with scalar/Bool
inputs and copyable record-bearing `Result` or named outcome outputs. It uses
existing Core words and generated C headers. Record-bearing inputs, mixed
provider/owner/host/view profiles and standalone compound JSON remain excluded.

```sh
./surface/vive api surface/tests/records/native-outcomes/source.vive \
  --entry produce_result
./surface/vive emit-core-export surface/tests/records/native-outcomes/source.vive \
  --entry produce_result --output /tmp/vive-producer.vive
```

The selected API adds `native_words` and factored `record_words`. Tag0/1 selects
Result success/error; named tags follow declaration order. Active record fields
flatten in declaration order, followed by zero padding to the maximum arm width.
An inactive zero is padding, not a value of an inactive nominal domain. Either
Result arm can carry records. Use the actual generated value header and always
check its outer `ok`; ordinary Source Err0 and all-zero success are distinct
from native false. Pointer and value-root failure publication remain separate.

[Eight independent histories](CASES.json) and [their contract](CONTRACT.md) were
frozen at `3980264dd` before production. They cover success/error record payloads,
snapshots, full-u64/signed/Bool leaves, active narrowing failure, named field order
and padding. Three static actors and an admitted raw-field route fault are separate.
The packet's pre-freeze literal review correction is recorded in [PLAN.md](PLAN.md).
The 75-method focused Source suite passes normally and under optimized Python,
including six new producer methods. [Earlier refusal expectations](ADOPTION.md)
have explicit producer-only adoptions; their original fixtures/failed receipts
remain separate. Finite Reference/native qualification is pending. No performance,
size, native theorem or whole-agent claim follows.
