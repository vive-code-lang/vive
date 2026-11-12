# Retained JSON surrogate transport counterexample

The pre-candidate Reference baseline received an emoji as JSON surrogate escapes
from Python's default ASCII serializer. Equality of two corrupted equal inputs
still returned true, but the frozen input-byte check correctly refused.

The [standalone probe](json-surrogate-probe.lean) imports only Lean. Under the
Core toolchain Lean4.19.0, `Json.parse` followed by String.toUTF8 produces:

| JSON string spelling | Observed bytes |
| --- | --- |
| escaped pair `\ud83c\udf4b` | `[0,0]` |
| direct UTF-8 `🍋` | `[240,159,141,139]` |

Run with `lake env lean --run ../surface/tests/host-fields/text/json-surrogate-probe.lean`
from Core. This isolates the observed dependency/input-route behavior without
changing Vive Core. It is not a native text-comparison failure or a claim about
other Lean versions. Python input tapes now use `ensure_ascii=False` to transmit
the exact same Unicode strings as direct UTF-8. Frozen manual strings/bytes,
provider, Source and native ABI stay unchanged. First producer/tape/report and
byte mismatch remain retained. No emoji case or region assertion is removed.
