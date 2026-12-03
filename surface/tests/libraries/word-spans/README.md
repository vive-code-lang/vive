# Read-only word inputs

A Surface function that takes `view input:Words` borrows unsigned 64-bit elements for the duration of the call. Its length counts elements. A helper can borrow the entire input or a half-open window. `Value(input[index])` checks the index, reads one word and checks that word against the chosen numeric domain. For `[7, 256]` and `Value = 0..255`, reading index 0 returns 7. Index 1 traps at the domain check, and index 2 traps at the bounds check. [Indexed-read fixture](values/source.vive) · [Word input and window rules](../../../spec/SPEC.md#s-library-004)

## Choose a test

| Change | Fixture |
| --- | --- |
| Element counts, index checks or result domains | [Scalar reads](values/README.md) |
| A helper receives part of an input | [Windows](windows/README.md) · [Nested helper windows](helpers/README.md) |
| A public helper forwards a view across an import | [Modules](modules/README.md) · [Forwarding](forwarding/README.md) · [Window aliases](window-forwarding/README.md) · [Import graph](module-dag/README.md) |
| Standard library lookup, count or search | [Word algorithms](../../stdlib/words/README.md) |
| A native caller passes a span to the checked provider | [Host cases](host-native.json) · [Native receiver](run_host.py) |

## Reproduce

From the repository root after [building the compiler](../../../README.md), run the component tests for declaration binding and the standard library API.

```sh
python3 -m unittest surface.tests.component.test_word_span_bindings \
  surface.tests.component.test_std_words
```

The binding tests examine Core formal positions, descriptor types and exit obligations. The standard library test assembles a temporary multi-file project and checks that aliases preserve nominal identity. For `test_word_span_source`, restore the `research` artifact group first. That test reads a retained provider declaration from `docs/research/results/readonly-word-spans/core.json.gz`. [Test workflow](../../../TESTING.md) · [Restore guide](../../../../docs/artifacts/README.md)

For the original end-to-end replay, use the [pinned receiver commands and inputs](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/libraries/word-spans/README.md#reproduce). Start with the passing source baseline, then create a candidate report. The runtime receiver consumes that candidate report. The mutation receiver needs the runtime's generated sources and input tapes in addition to its report. The host and editor receivers use their own frozen inputs. Preserve the tool revision for each phase.

## Outcomes and host duties

An ordinary error from a provider can return a tag and payload through a successful host call. A domain trap or a direct Core host refusal leaves the caller's output words unpublished. A reference fault also identifies the source location. The native Boolean result conveys success or failure. [Observation correction](observation-corrections.json) · [Error observer](error-observer.vive)

The caller supplies initialized, readable storage for the full call and aligned, writable storage for the outputs. The caller and provider must keep the borrowed input stable. The [host cases](host-native.json) cover empty and null inputs, alignment, address overflow, overlapping and adjacent regions, and exact effect order. Guard-page tests exercise both ends of the input. [Host preflight review](host-core-review.json)

## Qualified flow

The original whole-span corpus uses 80 histories across 22 programs. The run at Surface `7032bfe04` recorded 160 reference and 954 native observations across two requested call strategies. The separate host run recorded 180 native observations. Tool and mutation runs used Surface `2aef2892f`. Core tools were built at `7936fc668`. Use the [receipt index](../../../../docs/research/results/readonly-word-spans/summary.json) for the exact revisions, inputs and compiler profiles. The [composition rule](../../../spec/SPEC.md#s-module-023) describes how current admission treats unrelated declarations and earlier profile limits.

## Receipts and corrections

The [full historical guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/libraries/word-spans/README.md#receipts-and-corrections) links the complete source, runtime, host, editor and mutation reports. It also records two failed runtime attempts and two failed editor attempts. Read the [provider mask correction](effect-corrections.json), [output preflight correction](tool-corrections.json) and [admitted mutations](mutations.json) alongside the successful runs. The [build record](../../../../docs/research/results/readonly-word-spans/core-build.json) identifies the Core tools used to produce them.
