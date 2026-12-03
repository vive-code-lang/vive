# Resource forwarding: count the whole implementation

The qualified short declarations use the same public API and emit the same
Core/C as their explicit Surface wrappers. They also compose with private
resource implementations without changing acquisition, finalization or provider
authority. Read the [execution guide](../../../tests/modules/resource-forwarders/README.md).

That capability removes repetition, but its complete-source saving is modest:

| Counted source | Aliases, cl100k / o200k | Explicit wrappers, cl100k / o200k |
| --- | ---: | ---: |
| Client and bridge | 117 / 117 | 182 / 182 |
| Including both private resource modules | 1,391 / 1,371 | 1,456 / 1,436 |
| Including the checked Core provider once | 1,710 / 1,686 | 1,775 / 1,751 |

The client/bridge saves **35.7%**, while complete provider-inclusive source saves
only **3.66% / 3.71%**. This compares two Surface forms, not Surface with handwritten
Core. The deliberately same-spelled resource modules and shadowing helpers are
both counted; this visible development fixture is not a representative application.
No metadata, provider implementation or behavior is moved into an uncounted helper.
The common native observer/runtime, language teaching and transport are outside
this source-only comparison; they cannot be treated as free in a whole-task study.

The counter was committed at `dbac8976` before measurement. It verifies every
counted source against the qualified execution revision `e7eda420`. Both
tokenizers use tiktoken 0.12.0; all source bytes are counted without minification.
[Retained counts](../../../../docs/spec/results/surface-resource-forwarding-counts.json)

To recount the historical inputs, use a clean checkout of
[`dbac8976`](https://github.com/vive-code-lang/vive/tree/dbac897631bb219932010f62fcdcd217c4e0abb5) with its
Git history. The counter checks the shared resource provider against its execution revision.
Run from that checkout's root with `surface/authoring/requirements.txt`
installed in `.venv`.

```sh
.venv/bin/python surface/authoring/modules/resource-forwarders/count.py \
  --output .local/resource-forwarding-counts.json
```

The next useful screen should address repeated outcome branches and resource
contract declarations, with complete costs and independent behavior controls.
Do not add a spelling merely because its local wrapper looks shorter. Preserve
both error causes, nominal roles, input guards and every resource obligation.
The minimum 2x and whole-agent gates remain open; the earlier 2.15x unique-source
result is not an endpoint.
