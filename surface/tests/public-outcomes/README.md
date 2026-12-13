# Public typed outcomes

The [client](entry.vive) takes a generic `Result`, a `Report` with
several payload shapes and a `Signal` with two nullary cases.
Their [declarations](contracts.vive) also supply private and nominally
distinct types for negative tests.

Run a typed call and inspect its public contract from the repository root.

```sh
./vive run surface/tests/public-outcomes/entry.vive --entry read --inputs '{"tag":"Pair","payload":[1,3]}'
./vive api surface/tests/public-outcomes/entry.vive --entry read
```

The call returns 4. The selected API lists the cases of `Report` in
declaration order and the bounds of `N` and `E`. With structured
inputs, the host checks the tag, payload length and each field before
calling the entry, even if it ignores the value.

## Replay the boundary

With the Core tools built and the project's Lake on `PATH`, run the
[component test](../component/test_public_outcomes.py).

```sh
CC=clang python3 -m unittest surface.tests.component.test_public_outcomes
CC=gcc python3 -m unittest surface.tests.component.test_public_outcomes
```

The [word observer](words.vive) reconstructs the padded scalar packets
used by the [79 independent cases](cases.json). Their zero padding
belongs to this observer. The public functions use typed variants.
Reference and native C check every result and refusal. Mutated observers
omit the tag bound, skip a padding check or reverse the two operands of
`pick`. Each altered entry still compiles and gives the wrong result.
The test also exercises the [12 promoted inputs](promotions.json) as
structured host values, nested validation, nominal identity and edits.

## Recorded results

The [earlier protocol](PROTOCOL.md) and [refusals](rejections.json)
describe the former scalar compiler. Use its
[original replay and comparison scripts](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/public-outcomes)
with the revisions named in the reports. The
[effect](effects/README.md) and [nullary](nullary/README.md) reports
cover the earlier representation.

The [qualification](../../../docs/spec/results/surface-public-outcomes.json)
at `8e9c8718` used Core tools built at `06a1e940`. Clang and GCC each
recorded 182 Reference and 546 native observations. In the first attempts,
a promoted fixture supplied error code 3 to a domain bounded by `0..1`.
The corrected expectation retains the input as a trap and tracks the
additional valid boundaries separately from the original 79 cases.
The [reconciliation](../../../docs/spec/results/surface-public-outcomes-reconciled.json)
and [reproduction](../../../docs/spec/results/surface-public-outcomes-reproduced.json)
record Reference results and byte comparisons. The
[original report guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/public-outcomes/README.md) details the failures, promotions and tool pins.
