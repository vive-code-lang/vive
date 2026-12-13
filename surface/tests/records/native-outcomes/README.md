# Return a record inside a variant

The [producers](replies.vive) return a copyable result or report.
`produce_named` only constructs a payload in the `Have` and `Mixed` cases.
Run these commands from the repository root.

```sh
./vive run surface/tests/records/native-outcomes/replies.vive --entry produce_named --inputs -3 17 false 2
python3 -m unittest surface.tests.component.test_native_record_outcomes
python3 surface/tests/records/native-outcomes/typed.py
```

The first call returns `Mixed` with code 3, the record and a true flag.
The component and Rust checks replay the same [eight histories](CASES.json).
Rust matches the returned variant directly. A failed field conversion
refuses the call without returning a payload.

The Rust replay also covers 14 [plain products](../native/README.md) and
eight [variant inputs](../native-outcome-inputs/README.md), for 30 calls.
Safe Rust cannot supply an invalid Boolean, oversized byte, invalid tag
or explicit inactive padding. The Reference checks cover those seven
malformed inputs separately.

## Original qualification

The receipts and restrictions below apply to the earlier word-based interface.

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
remain separate. [Finite native qualification](QUALIFIED.json) passes at `c471d2e11`: 16 Reference,
32 pointer and 32 generated-value observations for the eight original histories.
Five refusal commands cover three separate static actors; an admitted same-API
raw-field route fault is detected by the unchanged oracle. All 67 command statuses
match (61 zero, five refusals2, fault consumer1), runner/supervisor exit0 and all
161 compiled imports remain unchanged. Nine owned ELF files retired200,704
allocated bytes after consumers. Prebuilt Core build provenance remains unknown.

Four historical selected APIs and eight emitted Core products remain exact across
the change. The broader Source run executed2,021 methods in313.643s and exited1 on one old
auto-planner producer-refusal assertion. A test-only adoption now checks the exact
occurrence count/selected emitter; the affected80-method suite passes normal/-O.
The original full failure remains separate; no clean full rerun is claimed.
[Verified100-member retention](../../../../docs/research/results/native-record-outcomes-linux.json)
preserves native, failed broad Source and corrected affected-suite receipts separately.
No performance, size, native theorem or whole-agent claim follows.
