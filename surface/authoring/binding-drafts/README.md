# Binding a scalar Core provider

Give the provider a [typed header](../../CORE_INTERFACE.md) and import
it by name. In the [working client](../../tests/component/test_binding_drafts.py),
`pub fn probe(val mode n:word) -> out:word ! out = core` gives the Core
body writable copies of both inputs. It returns the same output slot
on success and refusal. The caller passes the selector first, keeps its
original byte, and checks each returned word against the range for that exit.

Run the [seven independent cases](../../tests/authoring/binding-drafts/CASES.json)
from the repository root. The component test keeps the original provider
body, runs Reference and native C, and checks that refusal leaves the
native output untouched. Expect `OK`.

```sh
./dev build vive surfaceCompiler nativeC
python3 -m unittest surface.tests.component.test_binding_drafts
```

## First behavior and cost controls

The [prototype generator](https://github.com/vive-code-lang/vive/blob/034e3dce7de1375afd3ab74e4027f6dafd5b1375/surface/authoring/binding_drafts.py)
used a retired inquiry. The original runner and compiler are available at
the tested revision.
See the [study](../../../docs/research/lean-surface-contract-derivation.md).

Implementation `38dddf73b`; independent packet `034e3dce7`. The
[seven-context replay](../../tests/authoring/binding-drafts/README.md) passes
28 Reference and 56 native observations, explicit/draft × inline/shared, native
O0/O2. All 82 commands and runner/supervisor exit 0. This is finite development
evidence with prebuilt tools, not clean-room qualification or a fresh full suite.

The first mapping presentation **loses tokens** on exact recorded inputs:

| Input | cl100k | o200k |
| --- | ---: | ---: |
| Complete explicit Source | 103 | 105 |
| Draft template | 95 | 97 |
| Experimental mapping sidecar | 35 | 36 |
| Template + mapping | 130 | 133 |
| Generated prototype alone | 14 | 15 |
| Common provider, separate | 126 | 126 |
| Generator implementation, separate | 790 | 803 |

[Counts](counts.json) use tiktoken 0.12.0. The mapping is an experimental input,
not shipped syntax. Provider lookup, teaching, rechecks, repairs and whole-agent
totals remain unmeasured; hiding those costs cannot turn this into a gain.
Retain drafting as a correctness/tooling experiment. Do not adopt a per-binding
sidecar as a compression strategy on this evidence. Next compare reuse of an
already checked Source contract before proposing dedicated syntax.

[Retained runtime and cost inputs](../../../docs/research/results/binding-drafts-linux-20261116.json)
are available as a [release asset](../../../docs/artifacts/README.md). The
original run verified the downloaded inventory and replayed the saved inputs.
