# Observe errors before adding scope cleanup

For a current replay of all 31 histories, use the
[imported worker example](../../failure-scope/modules/README.md).
It reads these expectations, the native host and the scripted provider.
The [draft revision](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/resources/stored-choice/lossless)
retains the original sources and qualification commands described below.

## Earlier observations

The [design review](../surface/REVIEW.md) identified a limitation in the earlier
native observer: its scalar adapter merges an ordinary error and a trap. This
new corpus freezes 31 lossless histories before any observer, provider or syntax
implementation. Earlier qualified records remain unchanged.

A receiver must call Surface's tag/payload ABI directly. It must retain a
zero-valued success, a zero-valued error, distinct acquisition/operation/cleanup
codes, and unpublished trap outputs. The Core control must implement the same
entry guards and explicit replacement policy. This policy is an authored choice:
cleanup continues after refusal, and a later failed finalizer replaces the
carried error. With two failures, the first-acquired owner's cleanup runs last.

The physical provider will inject consuming refusal **after** successfully
closing the selected descriptors. This exercises a terminal that consumes on
both ordinary exits; it is not evidence for retrying an operating-system close
that failed. Log consuming-call order/results separately from descriptor order.
Constructor-refusal cleanup remains part of the explicit provider contract.

The lossless native observer and separately labeled Reference-executable scripted
twin are now qualified below. Timeouts fail qualification as their own
outcome. Only after the unchanged manual Source/Core baselines pass should an
opt-in failure-scope syntax candidate be implemented. Keep successful consumption
explicit, preserve all unmarked source behavior and reject propagation of a
refusal carrying an owner. No new language admission is granted by this corpus.

The five later holdouts were frozen before the receiver too: both 256-valued
ingress positions, a consumed out-of-range second result, failure of the remaining
cleanup during that trap, and a same-resource ordinary refusal. These preserve
the distinction independently reproduced by Core. Provider variants retain
separate labels; do not relabel altered behavior as the original provider.


## Native qualification

Matching `5393ff1c` tools pass 279 direct-ABI observations: all 31 histories
through inline Surface, shared Surface and the independent manual Core control,
each at Clang O0, O2 and fatal ASan/UBSan. The result distinguishes `Ok(0)`,
`Err(0)`, selected finalizer errors and traps with untouched outputs. Actual
open/primary/release events retain identity, value, order and consuming refusal.
[Retained raw receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/stored-choice-lossless-native.json).
Repeated observation views reconstruct from those receipts, not the oracle.

```sh
.venv/bin/python surface/tests/resources/stored-choice/lossless/check.py \
  --artifacts .local/lossless-native --lake /path/to/lake \
  --core-tools-built-from HEAD
```

The complete Surface suite passes 668 tests, including raw ABI/event and evidence
corruption controls. This qualifies the manual native baseline only. Core's
455-token peer program retains its earlier scalar-observer scope; this manual
Core control deliberately adds the lossless failure-policy workload.

## Scripted Reference receiver

`scripted.vive.in` replaces the foreign leaves with checked Core resources and
ordinary calls. It uses the original `Choice` library and its actual allocation
policy. `Trace.lean` observes entry slots of the open, release and primary witness
procedures while advancing the actual Reference machine. It also records returned
tag/payload, allocation attempts and remaining held bytes; it never reads the
expected JSON. No foreign leaf is allowed in this lowered program.

The receiver derives finite environment settings from corpus **inputs**. Release
bits map to owner 2 then owner 1 when both were acquired. If the first carrier or
second open refuses, only owner 1 reaches release, so bit zero applies to it.
This explicit mapping covers this client's frozen histories; it is not a proof
that a stateless script models arbitrary OS acquisition or release orders.
Logical resource identities and values remain separate. The independent expected
histories are compared outside the machine, after execution.

```sh
.venv/bin/python surface/tests/resources/stored-choice/lossless/reference_check.py \
  --artifacts .local/lossless-reference --lake /path/to/lake \
  --core-tools-built-from HEAD
```

Matching `4b084b83` tools pass all 93 observations: inline Surface, shared Surface
and the manual Core control across 31 histories in ten input-derived finite
environments. All outcomes, payloads, allocation attempts and ordered events agree
with the separate native run, and no held bytes remain. The fresh native run at
that pin repeats all 279 observations with the same normalized receipts as the
original apart from revision metadata.
[Raw Reference receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/stored-choice-lossless-reference.json).

This qualifies the pure scripted twin only. Physical descriptor counts, byte
requests and actual OS closes retain their separate native evidence and original
pins. The manual G0 baseline is complete for these histories; failure-scope syntax
still needs a frozen experiment, custody checks and fresh full-flow evidence.
