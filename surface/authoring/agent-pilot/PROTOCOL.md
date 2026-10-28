# Visible generation-and-repair pilot

This first model-driven pilot measures a controlled source-generation/feedback
loop, using the six already-public [scalar tasks](../tasks.json) and their
independent [formula/table oracle](../oracles.py). It checks the measurement
machinery before extending to resources, vectors, modules and maintenance.
It is not a held-out study, an unrestricted coding-agent benchmark or S3
acceptance. Retain the vector loss and the stronger Core controls elsewhere.

## Fixed treatments and tasks

Use `claude-opus-5-5`, max effort, through Claude Code's print interface with
tools, MCP and project customization disabled. The model only returns source;
the harness performs compilation and sends bounded feedback. Record the CLI
version, actual reported canonical model and every usage field. A named model
configuration does not attest immutable provider weights. Additional model
configurations and task families remain required for acceptance.

Run all six tasks in the published order: triangle, difference, clamp,
implication, tariff, compose. Use fresh context per task and language. Alternate
which language goes first in each pair. One repetition per pair is a development
sample; do not attach a population success claim to six observations. Freeze the
task, language primers, budgets and grader before the first task generation.

Both sides implement the same bounds and failure contract. Triangle uses the
requested increasing loop; compose calls the same checked increment helper
twice. Other tasks may use idiomatic conditionals/selects. The whole authored
file counts, including imports, guards, declarations and helpers. Generated Core
is never the direct Core baseline. Existing handwritten controls validate the
grader; the model receives neither those solutions nor this conversation.

## Attempts and checking

Allow at most three source submissions per task/language, with no human repair.
Use the same 900-second request timeout and CLI API budget setting of USD 2 per
request. The setting is a client limit, not an invoice or a guarantee of an
exact token cutoff. Record actual consumption and termination; never charge
unspent budgets as if they were consumed. If usage is unavailable after an
interruption, mark accounting incomplete rather than assuming zero tokens.

Require one source file. Accept either plain source or one enclosing Markdown
code fence, recording that format normalization separately; no code rewriting.
Each failed attempt gets the exact bounded compiler diagnostic or first oracle
mismatch. Repairs receive the original primer/task and every prior source and
feedback. Keep complete raw tool logs locally and the exact model-visible
messages in the reproducible record. Cap diagnostic text at 3,000 characters
per feedback and disclose truncation. A successful submission ends that task.

Admission is not behavioral acceptance. Check actual Surface-to-Core lowering
or direct Core, public callable admission, Reference and native Clang O0/O2,
GCC O2 and Clang ASan/UBSan against every original input. Failed calls must
leave output sentinels unchanged. Source-shape checks screen for the requested loop/increment and repeated
helper calls with comments removed. They are coarse checks, not proofs of the
algorithm: retained sources must also be inspected, and behavior is checked
independently. Run the established
controls and admitted wrong-result/missing-bound controls before model work.

Record format validity, frontend/admission stages, first independent success,
repairs and eventual success. Where Core loading combines parsing and name
resolution, report that stage as such; do not invent a separate parser result.
Timeouts, compiler failures, refusals and unsuccessful tasks remain in the cohort.

## Accounting and next decision

Keep provider usage and source counts separate. For Claude input consumption,
sum uncached input, cache creation and cache reads; report each component too.
Add output once, and retain reported thinking tokens as an output breakdown,
not another charge. Do not add per-model and aggregate usage together. See
[Anthropic's usage definitions](https://platform.claude.com/docs/en/build-with-claude/prompt-caching).
CLI list-price estimates are not evidence of actual billing.

Record full prompts, responses, feedback and final sources. Count source and
visible exchange text with pinned tiktoken 0.12.0/cl100k_base/o200k_base; those
tokenizers are comparison instruments, not Claude's internal tokenizer. Report
provider-metered totals separately. Hidden usage not reported by the provider
remains unknown. Internal compiler artifacts that were never sent to the model
are not model context; their execution time and artifact sizes are separate.

Publish every task's consumed totals, success and repair count. Show paired
ratios only for successful pairs, alongside all-attempt totals and
`sum(consumed tokens)/accepted tasks`. Zero accepted tasks is a failed treatment.
An incomplete usage record cannot pass a whole-task efficiency claim. Retain
cold teaching overhead; this cohort does not measure persistent-agent reuse.

Use failures and the cost breakdown to choose the next bounded compiler/tooling
change. Do not change the language or tune the primers partway through the
cohort. A required compiler fix ends that cohort; preserve its failures before
a separately labeled rerun. Minimum 2x aggregate source and whole-agent gates,
broader safety/resource coverage and cross-language comparisons stay open.

## Primer correction before the second cohort

The first completed cohort at `0cd92a26` had an inaccurate Core teaching rule:
it required vacating scalar locals at return and omitted compact `?` refusal
propagation. Core's checker permits live scalar locals at return. Every first
submission passed behavior, but this teaching was not a fair strong-Core setup.
Its complete results remain [retained](../../../docs/spec/results/surface-agent-pilot-first.json)
as diagnostic evidence, with that limitation; do not promote its ratios.

`02a68d58` corrects the primer and adds six compact handwritten Core controls.
All six pass the original oracles through Reference and all four native profiles,
in addition to the twelve original controls. The second cohort repeats the full
fixed task/order/budget/model protocol with the corrected primer. No compiler,
Surface primer, oracle or grading behavior changes between cohorts. This
teaching correction is not a language optimization or a controlled causal
ablation; stochastic model variation remains part of both development samples.

After the repair cohort, source review found another primer error: it listed
division/remainder as supported. The current scalar checker rejects both.
None of the six generation tasks, repair seeds or accepted submissions use
these operators. The retained prompts preserve the original text and its counted
cost; the current primer is corrected for future use. This correction does not
retroactively add an implemented arithmetic feature or change the observations.
