# Read-only word inputs

A Surface parameter such as `words:span` borrows unsigned 64-bit elements for the call. Its length counts elements. In [the client](borrowed.vive), `part := words[first..last]` borrows a half-open window. The call `operation(edit part, ..)` lends the window’s storage slot to a physical procedure. The [provider](provider.vive) indexes it from zero. Its elements remain read-only. Only the selected word must fit the requested result domain. [Word input and window rules](../../../spec/SPEC.md#s-library-004)

## Choose a test

| Change | Fixture |
| --- | --- |
| Element counts, index checks or result domains | [Scalar reads](values/README.md) |
| A helper receives part of an input | [Windows](windows/README.md) · [Nested helper windows](helpers/README.md) |
| A public helper forwards a view across an import | [Modules](modules/README.md) · [Forwarding](forwarding/README.md) · [Window aliases](window-forwarding/README.md) · [Import graph](module-dag/README.md) |
| Standard library lookup, count or search | [Word algorithms](../../stdlib/words/README.md) |
| A native caller passes a span to the checked provider | [Host cases](host-native.json) · [Native receiver](run_host.py) |

## Reproduce

From the repository root after [building the compiler](../../../README.md), run

```sh
./vive run surface/tests/libraries/word-spans/borrowed.vive --entry byte_at --inputs span:9,13,25 1 3 1
python3 -m unittest surface.tests.component.test_word_span_bindings
python3 core/bench/read-span/host/check.py --sanitize
python3 core/bench/read-span/host/rust.py
```

The first call selects `[13,25]` and returns `Ok(25)`. Index 2 returns the provider's `Err` case. Selecting a word above 255 fails the narrowing step, even when the caller discards the byte. The component test replays [the histories](behavior.json) through a checked import. The native checks exercise real pointers and Rust slices. [Test workflow](../../../TESTING.md) · [Restore guide](../../../../docs/artifacts/README.md)

For the original end-to-end replay, use the [pinned receiver commands and inputs](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/libraries/word-spans/README.md#reproduce). Start with the passing source baseline, then create a candidate report. The runtime receiver consumes that candidate report. The mutation receiver needs the runtime's generated sources and input tapes in addition to its report. The host and editor receivers use their own frozen inputs. Preserve the tool revision for each phase.

## Outcomes and host duties

An ordinary error from a provider can return a tag and payload through a successful host call. A domain trap or a direct Core host refusal leaves the caller's output words unpublished. A reference fault also identifies the source location. The native Boolean result conveys success or failure. [Observation correction](observation-corrections.json) · [Error observer](error-observer.vive)

The caller supplies initialized, readable storage for the full call and aligned, writable storage for the outputs. The caller and provider must keep the borrowed input stable. The [host cases](host-native.json) cover empty and null inputs, alignment, address overflow, overlapping and adjacent regions, and exact effect order. Guard-page tests exercise both ends of the input. [Host preflight review](host-core-review.json)

## Qualified flow

The original whole-span corpus uses 80 histories across 22 programs. The run at Surface `7032bfe04` recorded 160 reference and 954 native observations across two requested call strategies. The separate host run recorded 180 native observations. Tool and mutation runs used Surface `2aef2892f`. Core tools were built at `7936fc668`. Use the [receipt index](../../../../docs/research/results/readonly-word-spans/summary.json) for the exact revisions, inputs and compiler profiles. The [composition rule](../../../spec/SPEC.md#s-module-023) describes how current admission treats unrelated declarations and earlier profile limits.

## Receipts and corrections

The [full historical guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/libraries/word-spans/README.md#receipts-and-corrections) links the complete source, runtime, host, editor and mutation reports. It also records two failed runtime attempts and two failed editor attempts. Read the [provider mask correction](effect-corrections.json), [output preflight correction](tool-corrections.json) and [admitted mutations](mutations.json) alongside the successful runs. The [build record](../../../../docs/research/results/readonly-word-spans/core-build.json) identifies the Core tools used to produce them.
