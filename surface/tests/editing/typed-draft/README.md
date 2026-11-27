# Scalar return draft experiment

[The preview](../../../tools/typed_draft.py) reads one authored `return` in
an already checked root function. Pass its one-based Unicode keyword position.
The reply identifies the exact half-open codepoint range of the existing
payload and the pending result obligation (`Bool` or a declared numeric domain).
It lexes the same captured source as the checked authoring-site query, rather
than matching the expression text. It does not parse an unfinished expression,
write source, infer a fix, or exercise provider operations. An unfinished
preview is metadata, not an executable hole or permission to edit.

From a checkout with current pinned Core and Surface tools built:

```sh
python3 -B -m surface.tools.typed_draft input.vive --entry run --line 4 --column 3
python3 -B surface/tests/editing/typed-draft/check.py --lake /path/to/lake --report /tmp/typed-controls.jsonl
```

`--core-library FILE` uses the ordinary combined Surface/provider revision.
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
