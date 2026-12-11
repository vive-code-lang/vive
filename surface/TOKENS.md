# Surface token-efficiency target

Can an agent deliver the same behavior and guarantees in Surface using at
most half the tokens it needs in handwritten Core? The minimum target is
**2× efficiency in both authored source and complete agent tasks**. The
held-out study required for production syntax selection (S3/G2) is still
open. Read the [development results](#generation-and-repair-results) to see
how much the choice of task changes the answer.

## Two measurements, both required

Use **Surface tokens / Core tokens** throughout. Lower is better, and 0.50
means Surface used half as many tokens. For each model configuration, pair
the languages on the same task and repetition. Grade each submission against
the same independent expectations before counting it as accepted.

| Measure | What to count | Minimum result per model |
| --- | --- | --- |
| Authored source | For each pair accepted in both languages, count the complete source needed for the task, including declarations, helpers and adapters. Use each registered tokenizer. | Median of paired ratios ≤ 0.50 for every tokenizer. |
| Agent work on matched tasks | For those same accepted pairs, sum provider usage across **every attempt** to solve the task. This includes teaching, retrieval, tool feedback and repairs. | Median of paired ratios ≤ 0.50. |
| Agent work per accepted task | For each language, divide the tokens consumed across **all planned tasks** by the number accepted. Include costs from failures and timeouts. Then divide Surface's cost per acceptance by Core's. | Ratio ≤ 0.50. |

The last two rows answer different questions. The paired median describes a
typical shared success. Cost per acceptance captures expensive repairs and
unsuccessful work across the cohort. Zero accepted tasks or incomplete usage
makes that cost undefined. Report the known subtotal and the missing receipt.

## Compare source across revisions

Run the [source counter](authoring/source_tokens.py) from the repository root
with the [authoring dependencies](authoring/requirements.txt) installed. For
example, compare the standard libraries at the last two commits.

```sh
python3 surface/authoring/source_tokens.py HEAD~1 HEAD core/std surface/std --exclude core/std/tests
```

Choose files or directories to include, or omit them to count all regular
`.vive` files. The command reads both commits without changing the checkout.
It tokenizes each complete file separately, including comments and imports,
with `cl100k_base` and `o200k_base`.

To measure a syntax change across the libraries, packages and applications,
exclude tests, comments and the six literal tables of hash constants and
rotations. Replace `HEAD~1 HEAD` with the baseline and candidate revisions.

```sh
python3 surface/authoring/source_tokens.py HEAD~1 HEAD \
  core/std core/packages surface/std examples/benchmarks-game \
  examples/durable-kv examples/stdlib python/examples \
  --exclude core/std/tests --omit-comments --omit-tables \
  md5_constant md5_rotation sha256_constant sha256_rotations sha512_constant sha512_rotations
```

The [lexical filter](authoring/source_text.py) removes `#` and `//` line
comments and non-nested `/* … */` blocks. It preserves quoted strings,
backtick operands and ordinary blank lines. It treats rows starting with a
single `|` and rows indented under `instructions` or `asm fragment` as
literal assembly, preserving operands such as `#32`. It normalizes line
endings and drops rows containing only a comment. Table
exclusion matches a top-level `table NAME TYPE` through `end`, including
private and policy tables. It keeps the declaration and `end`. Check
`omitted_tables` for the number matched on each side. Generated tables
and inline literals remain in the count. If a rewrite changes the spelling
of fixed inputs such as the initial positions in `n-body`, check that their
values agree and report their effect on the totals separately.

In the JSON report, `matched` totals the paths present in both commits.
`shorter`, `tied` and `longer` count those files by token length.
`changed` gives both counts for each edited file, including edits that
leave its token count unchanged. Moves appear in `added` and `removed`.
Count any new helpers required by the same task and examine
each increase. Check both versions against the same expected behavior before
attributing a size difference to the language. This comparison measures
authored source and excludes model usage.

## Generation and repair results

In the public scalar pilots, `claude-opus-5-5` at max effort solved all six
tasks on the first submission in each language and condition. Generation
started from a description. Repair started with broken source and feedback
from the grader. Both trials used the corrected Core teaching material.

| Measure | [Generate six programs](authoring/agent-pilot/README.md) | [Repair six programs](authoring/agent-pilot/repairs/README.md) |
| --- | --- | --- |
| Final source tokens | 281 Surface / 354 Core<br>Paired median ratio **0.754** | 290 Surface / 360 Core<br>Paired median ratio **0.791** |
| Provider tokens | 18,743 Surface / 32,098 Core<br>Paired median ratio **0.517** | 20,574 Surface / 19,452 Core<br>Paired median ratio **0.759** |
| Cost per accepted task | 3,123.83 Surface / 5,349.67 Core tokens<br>Ratio **0.584** | 3,429 Surface / 3,242 Core tokens<br>Ratio **1.058** |

Repairing a missing terminator took 8,348 provider tokens in Surface and
3,182 in Core. That one pair explains how the repair cohort can favor
Surface at the median and still cost more overall. The source counts agree
under `cl100k_base` and `o200k_base`. Provider counts come from the model
receipts. The [original handwritten scalar probe](authoring/README.md)
measured source alone and used older controls (median ratio 0.670).

The [resource pilot](authoring/resource-pilot/README.md) shows why each
attempt needs its own disposition. The first v2 request consumed 12,303
tokens and ended in a provider refusal before compilation. The cohort
stopped before the paired Core request, leaving the ratio undefined.
For a complete application task with another baseline, the
[durable key-value study](../benchmarks/results/2026-12-02-kv-authoring/README.md)
compares Vive and Rust on one public task, including review and repair costs.

## Study protocol

1. **Choose the question.** Use exposed tasks to develop a mechanism or test a
   grader. For S3/G2, follow the [registration protocol](authoring/acceptance/REGISTRATION.md).
   Freeze at least 24 independent tasks covering scalar domains, collections,
   resources, concurrency, foreign integration and maintenance. Include both
   generation and repair, qualifying the required capabilities in both languages.
2. **Freeze the comparison before requests.** Record task, grader, compiler
   and library revisions, prompts, available tools, at least two pinned model
   configurations, named tokenizer versions, budgets, repetitions and order.
   Specify the success floor, non-inferiority criterion and sampling unit for
   uncertainty estimates. Qualify the controls and mutations that should fail.
3. **Collect every attempt.** Keep parse, admission and independent behavior
   outcomes. Record tool use, automatic rewrites, repairs, provider failures
   and timeouts. Sum disjoint uncached input, cache writes, cache reads and
   output once. If reported output includes reasoning, that reasoning is
   already charged. A visible-text recount describes a separate measurement.
4. **Read the report by model, family and task.** The
   [accounting guide](authoring/acceptance/README.md) documents the receipt
   adapters, JSON format and commands. Exit 0 means the record passed
   validation. Inspect `conditions` for each model and `conditional_sample_gate`
   for the finite cohort. The checks include complete accounting, the registered
   success floor, an accepted pair in every family, success in Surface on each
   task Core solved, and the three ratios above. Independent grading, the
   registration freeze and uncertainty analysis remain the study author's
   responsibility. Preserve the original receipts and publish every paired row.

## Fair Core baseline

Have a Core author review the direct implementation for avoidable machinery.
Give both languages the same libraries, information and target capabilities.
Match normal outputs, refusals, ownership on every exit, cancellation and
observable effects. Count task-specific glue on the side that needs it.
Generated Core is a compiler product. If the agent reads it while debugging,
its retrieval contributes to the request cost.

### Screen setup costs before another experiment

Suppose both languages require a common setup costing `B` tokens, and a
client costs `S` in Surface and `C` in Core. For `n` clients of that size,
the target requires `2(B + nS) ≤ B + nC`, or `n(C − 2S) ≥ B`. With
positive setup cost and `C ≤ 2S`, repeating the same client can never reach
the target. For distinct clients, sum their individual `C − 2S` margins.
When setup differs, count each side's actual imports and helpers. Report
cold cost and the measured number of reuses.

For example, the [operation continuation](authoring/operations/README.md#explicit-body-experiment)
costs 43 Surface tokens and 94 Core tokens. The margin is only 8 tokens.
Adding the same selected contract to each client gives 590 versus 641
tokens under `cl100k_base`, a ratio of 0.920. The
[context study](authoring/operations/CONTEXT.md) records the selection and
both tokenizer counts.

### Equal-factoring writer screen

The [writer study](authoring/public-owning-contracts/FINDINGS.md) shares one
policy body and two wrappers in each language. Under `cl100k_base` the
packages use 1,144 Surface tokens and 1,259 Core tokens. The Core count
falls to 1,141 when comment-only lines are removed. The behavior tests cover
finite histories, with differences in static authority and finalizer checks.

## What Surface should remove

Look for work the agent repeats across real tasks. Candidates include naming
instruction temporaries, restating slot layouts, spelling out the same
cleanup on multiple exits, or retrieving an entire module for one edit.
For each candidate, identify which facts the compiler can reconstruct and
which decisions belong to the author. Keep error policy, ownership,
arithmetic behavior and public contracts observable in the
[feature acceptance cases](FEATURES.md).

### Per-feature bloat review

Compare the proposal with the simplest existing API. Count all declarations,
helpers and context needed by a new caller. A body-only count can help locate
repetition. In the [113-procedure migration](../benchmarks/results/2026-11-16-surface-lift/README.md),
Surface saved 35.6% of body tokens, 21.3% of complete procedure tokens and
0.96% across the 92 containing files. Choose the scope that corresponds to
what the agent actually writes or reads.

### Compare an incremental port

Keep two counts. The whole program tells you whether a new contributor has
more code to read. A matched operation tells you which part of the change a
language feature could remove.

1. For the whole program, pin both revisions and separate implementation,
   host bindings and build files. Count shared source once, including any
   host implementation still present. Note new behavior and removed code.
2. For the operation, keep the same entry points, error behavior and host
   effects. Count the caller, helpers and changed library code. Show shared
   library costs separately so a reader can see the cost of the first use
   and of adding another caller.
3. Count tokens per file with the same tokenizer. Exclude comments and blank
   lines, preserving literal contents. List any excluded generated data.
   Count symbolic tables, hand-written assembly and repeated declarations.
4. Compare the checked procedures, exports and native code using one compiler
   build. If the code changes, measure the complete operation and check both
   success and refusal. Record compiler upgrades separately.

Start with the largest repeated operation. Identify what varies before choosing
an abstraction.

| What varies | What to share |
| --- | --- |
| Element type or comparison | Write one generic procedure. If callers need distinct exits or borrow different storage, keep those decisions with the caller. |
| Concrete operations, widths or symbols | [Instantiate a family](../core/design/packages.md#share-a-private-helper-across-modules) over the supported combinations. Check the generated code size as well as the source size. |
| Report keys or wire labels | [Reflect declared names](../core/design/packages.md#share-integer-codes-with-a-c-or-c-caller). List the fields in the required output order. Keep explicit labels when renaming a field must preserve the wire format. |
| A lookup spanning several tables | [Derive the index](../core/design/packages.md#derive-a-lookup-from-several-code-families) from the original declarations. Keep stable wire values in columns. |
| A dispatcher with several hot paths | [Compile each worker with its callees](../core/design/packages.md#compile-a-host-export-with-its-callees). Give callers one entry and check each path's runtime and code size. |
| A repeated set of inputs | Splice an input-only `signature` into the headers and [forward matching places](SYNTAX.md) at the call. Keep edit and failure obligations visible. |
| Storage and the host interface | [Borrow fields and windows](SYNTAX.md#parameter-access-and-writeback) and [pass ranges from C++](../core/design/packages.md#pass-borrowed-ranges-from-c20). Check that the pointer still reaches the original storage. |

Use [grouped exports](../core/design/packages.md#declare-dependencies-and-exports)
for repeated host symbols. Report build-file savings separately. When two
implementations still maintain the same state, trace a whole operation across
the boundary and see which copy, decoder or wrapper the caller can delete.

### Runtime and compile-time guardrails

Check both implementations against independent behavior tests through the
appropriate reference and native routes. Measure cold and incremental compile
time, CPU and peak memory when the change affects inference or specialization.
For a runtime change, include allocation, copies, dispatch, required libraries
and the complete call with actual host data. Report these costs alongside the
token measurements. See the [test guide](TESTING.md) and [benchmark suite](../benchmarks/README.md).

### Going beyond the minimum

Once the registered cohort meets the floor, use the per-family results to
choose the next experiment. Vary one mechanism at a time to attribute the
cost of teaching, retrieval, generation and repair. Comparisons with
established languages use their own idiomatic controls and REQ-002's
provisional 0.80 threshold. See the [evaluation protocol](../docs/vive/11-evaluation.md),
[syntax candidates](SYNTAX.md) and [plan](PLAN.md).

## Source studies by design question

These public studies preserve their original sources, controls and counting
boundaries. Use the linked reports when designing a new experiment. The
[earlier guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/TOKENS.md)
retains the full historical commentary.

### First resource source diagnostic

The [explicit owner client](authoring/resources/README.md) used 460 tokens
including a 132-token forwarding adapter. The Core control used 427 or 431
tokens depending on the tokenizer. Its guards differed outside the thirteen
tested cases. The [owner/count study](authoring/count-resource/accounting/RESULTS.md)
traces the cost from the client through the provider, observer and SDK.

### Private policy-helper cost

Factoring policy into helpers raised cold source cost from 329 to 368 tokens
on both tokenizers. The [policy count](../docs/spec/results/surface-owner-policy-source.json)
includes declarations and both helper bodies.

### Retained-input source accounting

Removing the transaction wrapper increased the complete Surface client from
896 to 912 tokens under `cl100k_base` and from 898 to 917 under `o200k_base`.
The [record](../docs/spec/results/surface-retained-source.json) and
[counter](authoring/resources/transitions.py) cover two Surface forms.

### Private retained-owner helper cost

Nested owner helpers used 415 tokens against the direct client's 329. The
[helper count](../docs/spec/results/surface-owner-helper-source.json) charges
the shared provider separately.

### Exact private outcome inputs

Inferring closed private inputs saved about 4% of Surface source. The
[outcome study](../docs/spec/results/surface-outcome-inference-cost.json)
also measured warm checker CPU. The [byte-access spelling study](tests/libraries/borrowed-bytes/syntax/README.md)
estimated a saving of 12 out of 370 tokens across eight module sets.

### Private operation body screen

The [operation study](authoring/operations/README.md) counts forwarding,
explicit bodies and direct continuations with provider costs. The
[loader qualification](tests/operations/composition/ADMISSION.md) records
admission for the continuation at its own revision.

### Nested lifecycle source diagnostic

The [settlement study](authoring/operations/SETTLEMENT.md) counted four
client fragments. Local efficiency ranged from 1.94× to 2.45×. Including
the provider and helpers reduced the savings to about 3.5–5%.

### Qualified private projection diagnostic

The [two-getter study](tests/projection-catalog/accounting/README.md) used
157 Surface tokens and 251 Core tokens under `cl100k_base`. Charging the
provider and host brought the totals to 1,093 and 1,187.

### Complete focused-maintenance source screen

The [six edit fixtures](tests/context/focused-edits/SOURCE-COUNTS.md) gave
program-only ratios of 0.722–0.818 and provider-inclusive source ratios of
0.821–0.885. The later [E05 model trial](authoring/resources/maintenance/results/STUDY-01.md)
measured actual requests on one edit. The Surface/Core usage ratio was 0.965
with full source and 1.132 with focused context. All four first submissions
passed. The focused Surface packet included extra origin and authority facts.

For other baselines, the [PCM24](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/authoring/README.md) and
[PNG Paeth](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/authoring/paeth/README.md) pilots compare C11
with direct Core on published codec tasks.
