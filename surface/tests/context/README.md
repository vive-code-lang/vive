# Checked-source context experiment

Use these tests when changing what an agent receives after selecting a function. The structured reply describes the selection. The source reply includes every file in the loaded Surface graph, including unused private bodies. Both formats require the graph and the selection to pass checking. In `auto` mode the [inspector](../../tools/context.py) compares the serialized UTF-8 byte lengths and chooses the structured reply on a tie.

## Check format selection

From the repository root after [building the developer tools](../../BUILDING.md), inspect the sum fixture and run the [format tests](../component/test_context_formats.py). The tests reconstruct the returned files in a fresh directory and compare the selected API and emitted Core.

```sh
python3 -m surface.tools.context surface/spec/examples/sum.vive --entry sum_to --format source
python3 -m unittest surface.tests.component.test_context_formats
```

The `files` field contains the source text and `revision` identifies the checked snapshot. Consult `boundaries` for the stages the inspection reached. Use the [editor guide](../../EDITING.md) for a revision-checked write.

## Choose a related experiment

| Question | Fixture |
| --- | --- |
| Can the same checked provider be observed after a file or import changes? | [Provider snapshots](checked-snapshot/README.md) and [captured queries](captured-query/README.md) |
| What resource ownership information can a selected function expose? | [Custody inspection](custody-inspection/README.md) and [owned joins](custody-owned-join/README.md) |
| Which source introduced a scoped obligation? | [Scope origins](scope-origins/README.md) and [scoped recovery](scoped-recovery/README.md) |
| Can a focused edit preserve its dependencies? | [Focused edits](focused-edits/CONTRACT.md) and [provider-bound edits](../editing/provider-snapshot/README.md) |
| How does the reader handle a changed installation? | [Refresh study](installed-refresh/README.md) |

For the original cost comparison, the [selection corpus](formats.json) fixes 17 tasks. The [measurements](../../authoring/context-cost.md#checked-source-format-follow-up) count complete requests and replies under two tokenizers, including cases where the smaller byte response cost more tokens. See the [original protocol](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/context/README.md) for the scope of the recorded tests.
