# Observe errors before adding scope cleanup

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

Next implement and compare the lossless native observer and a separately labeled
Reference-executable scripted twin. Timeouts fail qualification as their own
outcome. Only after the unchanged manual Source/Core baselines pass should an
opt-in failure-scope syntax candidate be implemented. Keep successful consumption
explicit, preserve all unmarked source behavior and reject propagation of a
refusal carrying an owner. No new language admission is granted by this corpus.

The five later holdouts were frozen before the receiver too: both 256-valued
ingress positions, a consumed out-of-range second result, failure of the remaining
cleanup during that trap, and a same-resource ordinary refusal. These preserve
the distinction independently reproduced by Core. Provider variants retain
separate labels; do not relabel altered behavior as the original provider.
