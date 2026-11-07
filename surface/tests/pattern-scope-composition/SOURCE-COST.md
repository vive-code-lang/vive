# Complete source-form cost

The frozen pattern and explicit-match programs have the same qualified finite
behavior. Count their complete files, including declarations, called helpers
and the unused helper. The two policy spellings give identical token counts;
they are not two independent tasks.

| Encoding | Pattern Source | Explicit-match Source | Pattern + provider | Match + provider |
| --- | ---: | ---: | ---: | ---: |
| cl100k_base | 321 | 348 | 576 | 603 |
| o200k_base | 324 | 351 | 579 | 606 |

This removes 27 tokens: about 8% of Source or 4.5% with the shared provider.
Both treatments are **Surface**, so this establishes neither the minimum 2×
comparison against direct Core nor whole-agent savings. The host implementation,
adapter, observer, transport, SDK, teaching, context, tool replies and repairs
are outside this source-form screen. Runtime and compile performance were not
measured by counting tokens.

[Exact inputs and counts](results/source-counts.json) use the original fixture
revision and tiktoken0.12.0. Joined counts tokenize the complete Source text
followed by the complete Core provider text; no fragment-additivity assumption
is needed. Reproduce with:

```sh
.venv/bin/python -B surface/tests/pattern-scope-composition/source_counts.py \
  --check surface/tests/pattern-scope-composition/results/source-counts.json
```

The next useful design target is removing the artificial helper boundary for
a local pattern inside a resource scope while preserving custody and budgets.
That is a proposed admission extension, not a result of this cost screen.
Keep the earlier negative complete-task study; do not repeat its already
passing tiny task merely to seek a better ratio.
