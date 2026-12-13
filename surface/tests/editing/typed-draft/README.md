# Scalar return draft experiment

This is a historical study. Its commands use the [registered
checkout](https://github.com/vive-code-lang/vive/tree/5ed5d960cffbfb28a78bd237bebeffb1178abc53/surface/tests/editing/typed-draft)
and the toolchains named for each trial. The old preview and collectors
depend on the retired scalar frontend. For current source, [typed
holes](../../../../editors/vive/README.md#typed-holes) describe unfinished
expressions. Use [checked body edits](../../../EDITING.md) to validate
and publish a replacement. The packets and results below remain frozen.

[The preview](https://github.com/vive-code-lang/vive/blob/5ed5d960cffbfb28a78bd237bebeffb1178abc53/surface/tools/typed_draft.py) reads a scalar return in an
already checked root function. Pass the one-based Unicode position of
`return` or the opening `=>` of an expression body. In
`pub pick(x:Word) -> Word => if x > 0 then x else 1;`, column 26
selects the whole conditional expression. Payloads with nested braces are unsupported.
The reply identifies the exact half-open codepoint range of the existing
payload and the pending result obligation (`Bool` or a declared numeric domain).
The compiler reports the checked scope of the selected statement. The preview
uses tokens from that same source snapshot to locate the payload. It leaves
the source and provider untouched. To validate and publish a candidate, pass
the completed body and the same revision to the ordinary writer.

Run the preview on the [byte client](../../stdlib/bytes/client.vive) after building the checkout’s Core and Surface tools.

```sh
python3 -B -m surface.tools.typed_draft surface/tests/stdlib/bytes/client.vive --entry window_reverse --line 9 --column 3
python3 -B surface/tests/editing/typed-draft/check.py --lake /path/to/lake --report /tmp/typed-controls.jsonl
```

The preview selects `b.reverse(input[first..last])`. It uses the bundled byte
library and its provider. The revision covers Surface sources only. Pass
`--core-library FILE` to use the combined Surface/provider revision.
An optional `--expect` checks that revision during preview; the existing
writer must still recheck before publication. Re-preview when sources move.
Unselected, unchecked and non-scalar results refuse. This is an internal
research command, not part of the maintained editor or language contract.

## Independent grading

[The packet](cases.json) was frozen before any model call. Exact body prefix
and suffix, expected types and observations are authored independently of the
preview's result. The grader first invokes the same real writer for both arms,
then checks byte preservation and verifies that the original semicolon was
not swallowed by a comment. It runs the edited function via the Surface
driver's Core Reference path against independent expectations. All input
combinations of the three small trial domains are covered, including traps.
Alternate correct spellings are accepted; an identical-layout wrong nominal,
wrong return, changed value and skipped intermediate failure are rejected.
The provider control proves an ordinary fresh edit succeeds, then changes a
private provider body without changing its public interface. Both preview and
writer reject the old combined revision without changing the client.

## Matched development trial

The optional `--claude claude` runs three tasks per arm, one fresh tool-free
request at a time, up to two submissions. Both arms receive the same intent,
location, full current source, writer, and diagnostic opportunities. The typed
arm adds the focus and obligation only. Behavioral retry feedback gives the
failure category, never private inputs or expected outputs. Arm order
alternates by task (not balanced in this odd-sized cohort). Reported latency,
cache categories and prices are descriptive only. Model answers are not
randomized across multiple orders or held-out families.

The JSON Lines report records the source provenance, prompts, each provider
reply before grading, tool validation time, first/final outcomes and total
elapsed time. Consume all provider input categories plus output; report
missing usage and missing reported cost separately. Price estimates are not
billing. Setup to build the compiler is separately accounted; every task's
inspection, preview if used, attempts and validation are included in task time.
Use a new report outside the checkout and retire it after extracting non-private
evidence. This trial does not establish an authoring gate, a syntax change,
a native correctness claim or a whole-agent efficiency result.

## November 27, 2026 result

With pinned Lean 4.19.0 and Claude Code 2.1.331 (`claude-sonnet-4-6`,
low effort), `check.py --claude` exited 0. The writer accepted eight
control repairs across 223 observations and rejected seven independent
mutations. The preview returned six exact ranges, and both read and write
refused the stale provider token despite an unchanged public interface.

| Arm | Accepted (first and final) | Submissions | Known tokens | Provider-estimated USD | Task seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| Text | 0/3 | 6 | 5,825 | 0.019299 | 15.510 |
| Typed preview | 1/3 | 5 | 5,101 | 0.019353 | 11.855 |

No incomplete pairs or missing prices/usage. The typed success preserved
the intermediate trap over all nine inputs. Both arms invented unsupported
nominal conversion spellings. On branch focus, the text arm preserved the
program's branch structure but reformatted untouched bytes, while the typed
arm dropped the enclosing branch. The whole-body response contract therefore
conflates locating a repair with reproducing code outside it. A separate
comparison should hold candidate payloads constant and contrast generated
whole bodies with a writer-side splice using the exact revision-bound range.
These three paired cases do not establish a general improvement, speedup
or cost reduction. See the [research record](../../../../docs/research/math-corpus-coverage/experiments.md#preview-a-scalar-surface-return-without-executable-holes).

## Compose a payload without reproducing the function body

With the revision returned by the preview, add
`--expect REVISION --payload='-n'` (use `=` for a leading minus). The
command rechecks the source/provider revision and lexes the complete
proposed source to require that the original return terminator remains a
token. It returns an unchecked candidate body; it never publishes it.
Give that body and the same revision to the ordinary writer for real
type and freshness validation.

```sh
python3 -B surface/tests/editing/typed-draft/check_splice.py --lake /path/to/lake
```

The fixed-payload controls exited 0: four accepted and published edits
with 201 Reference observations, including the branch that defeated both
model arms. A new statement, a hidden terminator, empty and comment-only
payloads, and absent or stale revisions refused. A type-invalid candidate
was composed but never written. Provider freshness used the same normal
writer, and both preview and writer rejected the stale bound token.
The original controls still pass. This run tested edit mechanics with
known payloads; it is not a second model trial.

## Fresh payload-only comparison

The separate [frozen packet](payload-cases.json) covers narrowing, an early
return, signed strict ordering and a preserved intermediate plus final
overflow bound. Both model arms see the same actual source, authored
coordinates, payload-only response instruction, and a verified nominal
conversion example with different domains and bounds. Both submit to the
same revision-bound splice and ordinary checked writer. Only the typed arm
receives the checked focus and obligation. Order is balanced (two pairs
start with each arm); this pilot does not isolate the effect of the example.

```sh
python3 -B surface/tests/editing/typed-draft/check_payloads.py --report /tmp/payload-controls.jsonl
python3 -B surface/tests/editing/typed-draft/check_payloads.py --claude claude --report /tmp/payload-cohort.jsonl
```

Before any model call, alternate accepted spellings, incorrect behavior,
type mismatch and a changed terminator challenge the real grader. Held-out
input and output expectations cover each finite task domain and are never
included in model feedback. The shared example is separately executed
including both destination bounds. This is a new cohort; do not pool it
with the earlier whole-body responses.

### November 27, 2026 payload-only result

Both arms first accepted two tasks and finally accepted three. Strict
comparison and double-boundary preservation passed on the first attempt;
narrowing passed on retry. Early increment failed twice in both arms:
the models invented checked-add calls or applied `?` to a non-Result
return. The fixed `n+2` control passed all ten inputs, including traps.

| Arm | First / final | Submissions | Known tokens | Provider-estimated USD | Task seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| Text | 2/4 / 3/4 | 6 | 6,119 | 0.025299 | 14.742 |
| Typed | 2/4 / 3/4 | 6 | 6,506 | 0.039540 | 16.613 |

No missing provider usage, prices or task pairs. The controls accepted
eight alternate repairs (84 Reference observations), rejected eight
mutations, and checked seven outcomes of the shared conversion example.
The executed cohort used Claude Code 2.1.331, `claude-sonnet-4-6`, low
effort, with no tools. The matched sample does not justify default typed
metadata, comparative billing predictions or a language syntax change.

## Checked-arithmetic example comparison

The [frozen arithmetic packet](arithmetic-cases.json) covers an early
addition, signed subtraction, a low intermediate followed by a high
final bound, and a checked multiplication followed by subtraction.
The reviewer can exhaust each input domain without seeing model answers.
Both arms get the same source, nominal conversion example, payload-only
writer, and at most one retry with the same kind of feedback. Neither
gets typed preview data. Only the arithmetic arm sees an example of
plain addition, a trapping intermediate, and checked versus explicit
wrapping addition on a full word. Execute those exact example bytes at
the boundaries before either arm runs. The tasks measure near transfer
from a syntax example, not general arithmetic learning. Wrapping is an
example control, not a held-out model task. Do not pool these results
with earlier cohorts.

```sh
python3 -B surface/tests/editing/typed-draft/check_payloads.py --arithmetic --report /tmp/arithmetic-controls.jsonl
python3 -B surface/tests/editing/typed-draft/check_payloads.py --arithmetic --claude claude --report /tmp/arithmetic-cohort.jsonl
```

### November 28, 2026 result

| Arm | First / final | Submissions | Known tokens | Provider-estimated USD | Task seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| Diagnostics | 2/4 / 2/4 | 6 | 6,141 | 0.025821 | 12.484 |
| Arithmetic | 3/4 / 4/4 | 5 | 5,708 | 0.034713 | 10.978 |

Both arms solved both intermediate-bound cases on the first try. The
arithmetic arm solved subtraction immediately and early addition on
retry. The diagnostic-only arm invented `+?`, `+!`, and `checked_sub`;
an example did not eliminate every first-attempt error.

The current runner exited 0: 16 independent controls, 108 reference
observations, seven common conversion observations, and 12 arithmetic
example observations. The six accepted model answers passed 71 further
reference observations. All 11 model responses and all four pairs were
complete. Use a larger preregistered cohort before changing defaults.

## Length-matched scalar comparison: registration, not a model result

**Question.** Does showing the executed arithmetic example rather than an
equally long executed neutral example improve first-submission behavioral
acceptance on eight new tasks for `claude-sonnet-4-6` at low effort? Freeze
this protocol, [packet](matched-cases.json), [runner](https://github.com/vive-code-lang/vive/blob/5ed5d960cffbfb28a78bd237bebeffb1178abc53/surface/tests/editing/typed-draft/check_matched.py),
prior example bytes and ordinary grader in a commit **before** generation.
Tasks are held out from the prior cohort and from the answering model, not
secret from repository readers. Do not use a model session that saw this
registration. Do not pool the pilot, add tasks, swap models, tune the
prompts or rerun a failed generation.

Both conditions share the conversion example and identical first prompts
except for the example body: each is 280 ASCII bytes, four functions and
two domains. Neutral demonstrates parameter selection, identity and a
literal, not an arithmetic operator. This matches visible byte length,
not provider tokenization or conceptual complexity. The first four tasks
are near transfer; the last four are not example-shaped: interval
membership, clamping, magnitude and Boolean-controlled reflection.
Each task runs under both arms, alternating first arm within each group.
No tools, retrieval, repository cwd, session persistence, typed obligation,
oracle rows, reference answers or cross-arm feedback. Up to two submissions
per arm; on failure show only the prior submission and its grade category.

**Grading and analysis.** Use the same revision-bound splice, checked writer,
unchanged-byte and terminator checks and Reference execution in both arms.
The separate expected value/trap tables enumerate every input; they are
not generated by executing the control payloads. Primary: report paired
first-attempt wins/losses/ties (both pass, neither passes) and the
acceptance-rate difference `(arithmetic wins - neutral wins) / pairs`.
Secondary: same table after one permitted repair. Give counts for the
pinned model overall, by near/transfer group, and both verdicts for each
task, including every non-example-shaped task. Report attempts, provider
usage including both cache categories, reported USD (not billing), latency,
missing rows and actual CLI/model identity. An invalid envelope, missing
meter or different served model stops collection. Retain partial receipts,
separately report incomplete and unstarted pairs against the planned eight;
do not impute them or claim a complete cohort. This descriptive study
does not test #76, defaults, native correctness or general model superiority.

**Qualification (December 12, 2026 UTC).** Base `65aee0f91c`, wheel source
`5381906282`, CI run `48904732096`, `linux_x86_64`; wheel SHA-256
`3280ec1d558090dcf402c5d5985b62f554894e6546e36101efc1683895f3a2b6`.
Run from the checkout with the wheel's extracted `libexec/vive/bin/compiler`
and a new report path outside it:

```sh
python3 -B surface/tests/editing/typed-draft/check_matched.py \
  --wheel-compiler "$compiler" --report "$scratch/qualification.jsonl"
```

Exit 0: 16 accepted controls, 90 observations, 16 rejected controls;
7 shared conversion, 12 arithmetic and 4 neutral example observations.
The report pins the packet, runner, imported graders and compiler.
Qualification made no model calls. The subsequent
[frozen cohort](../../../../docs/research/math-corpus-coverage/experiments.md#compare-equal-length-executed-examples-on-new-tasks)
completed at `5ed5d960cf`: both arms accepted the same five tasks. Do not
repeat generation to restore the results. Use `python3 scripts/artifacts.py
restore scalar-guidance-results scalar-guidance-qualification --from release`
from the repository root. Raw responses remain private.
