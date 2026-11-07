# Settle once, then recover

This is an independently specified, informed development task. It has no compiler,
query, Reference/native, editor or agent-cost result yet. The earlier
[internal origin pilot](../scope-origins/README.md) remains separately qualified.

Change only the private worker body in the original scope-origins before source:
recover a read refusal as Ok(0) when work_code is zero, after consuming the exact
acquired resource once. A failed close remains an error, including Err(0).
Nonzero work errors retain the existing keep policy. Acquisition refusal, range
guards, the successful read path and surrounding source must keep their behavior.

The [contract](CONTRACT.md) and [literal histories](HISTORIES.json) were sealed
before the candidate body. [Independent review](REVIEW.md) selected three
[additive controls](ADDENDUM.md), with separate [complete literals](ADDENDUM.json),
before any candidate/compiler execution. The original answers remain unchanged.

| Cohort | Rows | Purpose |
| --- | ---: | --- |
| Original main task | 10 | Recovery, error zero, custody, guards and trap cleanup |
| Informed neighbors | 3 | Preserve the Ok(9) wrapper and distinguish a scalar shadow |
| Review additions | 3 | Preserve success-path close refusal, open Err(0) and ignored-payload validation |

These are 16 selected development histories, not independent held-out tasks or an
exhaustive payload matrix. Malformed selected read Err(64) remains a named optional
gap with historical S12 coverage, not newly qualified coverage. Semantic owner O
in the tables must later be checked against actual physical identity; it is no
native observation by itself.

Keep before/after editions distinct. The shadow neighbor has its own run-body
edit, rather than a private worker. Freeze and qualify a complete idiomatic Core
control with shared settlement and trap-unwind helpers; generated Surface Core
is not the comparison arm. Preserve the different static guarantees.

Next: qualify ordinary Source prerequisites and the independent Core control,
then freeze the actual captured-observation/editor and runtime receiver contracts.
A focused view may follow only after complete 16 KiB reply admission and actual
source/provider/dependency freshness. Full teaching, tools, failures, repairs and
verification count toward any later cost result. Minimum 2× remains open.

## Informed source candidates

[Task explanation](TASK.md), [candidate notes](CANDIDATE.md), the braced
[worker body](worker.body) and [shadow body](shadow.body) are authored suggestions,
with complete [main](candidate-main.vive), [wrapper](candidate-wrapper9.vive) and
[shadow](candidate-shadow.vive) source files. Their
[mechanical inventory](candidate-inventory.json) checks literal splicing only;
no ordinary admission or tool transaction has run. Original seeds remain in
`../scope-origins/`.

The [Core factoring outline](CORE-CONTROL.md) is not an admitted comparison
program. [Accounting](ACCOUNTING.md) defines what a later task must charge;
no paid requests or efficiency measurement has run.
