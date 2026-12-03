# Public typed outcomes

Use [these exports](entry.vive) to test passing a `Result` or a named sum
across a public function boundary. For example, `identity` returns a report
declared in the [imported contracts](contracts.vive), and `pick` chooses
between two results. Both inputs of `pick` must be valid even when the body
uses only one. The callable entry checks the tag, the selected payload and
zero padding before the body can produce a result or an effect. See
[S-OUTCOME-006](../../spec/SPEC.md#s-outcome-006).

## Check the compiler

From the repository root, after `./dev build`, run these commands.

```sh
./surface/vive check surface/tests/public-outcomes/entry.vive
python3 -m unittest surface.tests.component.test_public_outcomes
```

The CLI should report `status: checked`. The tests inspect emission, located
refusals, selected API types, alias identity and edits. Use the
[physical-effect cases](effects/README.md) if a change could delay an input
guard until after a file operation. Use the [nullary cases](nullary/README.md)
if a change removes payload dispatch for a sum whose alternatives have no
fields.

## Replay the callable boundary

The [protocol](PROTOCOL.md) separates [literal cases](cases.json),
[refusals](rejections.json) and [previously rejected programs](promotions.json).
The [runner](replay.py) takes each emitted Core unit through admission,
Reference and native C at O0, O2 and with sanitizers. It mutates tags,
padding checks and argument order to exercise the oracle. Use a clean
checkout, `LAKE` set to the absolute path of Core’s pinned Lake executable,
and `CORE_BUILD_REVISION` set to the full commit that built the Core tools.
From the repository root, use a fresh output directory for each compiler.

```sh
out=$(mktemp -d)
python3 surface/tests/public-outcomes/replay.py --lake "$LAKE" --cc clang \
  --core-tools-built-from "$CORE_BUILD_REVISION" \
  --artifacts "$out/artifacts" --report "$out/report.json"
```

For GCC, repeat with a fresh `out` and `--cc gcc`. To compare emitted Core
and C with an earlier run, [reconcile.py](reconcile.py) takes that run’s
report and artifact directory and repeats the Reference observations.

## Recorded results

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
