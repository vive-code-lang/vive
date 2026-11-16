# Scalar binding drafts

Internal experiment: [binding_drafts.py](../binding_drafts.py) generates ordinary
existing prototype syntax from an explicitly selected provider and explicit
Source parameter/result types. It uses the real Lean parser and checked inquiry;
`recheck` computes a fresh binding in the supplied surrounding module. The saved
draft plan grants no authority.

The initial slice requires retained scalar word inputs and one word per exit.
It infers no numeric bounds, owner policy, finalizer, generic instance, effect or
capability. Missing options refuse. The caller must still use normal provider
source/closure checks for emission and actual Core/native execution.

Run the [independent component controls](../../tests/component/test_binding_drafts.py):

```sh
.venv/bin/python -m unittest surface.tests.component.test_binding_drafts
```

This is neither a public command nor new grammar. Generated prototypes and
mapping/query/recheck costs must all be counted before claiming agent savings.
See the [research and next gates](../../../docs/research/lean-surface-contract-derivation.md).

## First behavior and cost controls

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
restore from the private Release; downloaded inventory and original/restored
saved-reader checks all exit 0. The retained development packet is not a fresh
full-suite qualification.
