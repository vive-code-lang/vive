# Settle once, then recover

The [reader](reader.vive) has two callers. `run` allows recovery on a
failed read with primary code zero. If closing succeeds it returns `Ok(0)`.
If closing refuses it returns the close error, even when that code is zero.
`fallback_trap` narrows its wider input only on read failure and keeps the
earlier error. A failed conversion runs the installed close handler.

Inspect `worker` at the recovery match and at either return. The call to
`close` owns `h` on entry. Neither return owns it. Use `sourceName` to
relate a physical slot to its lexical binding. With a shadowed name, the
instruction and owner list identify which slot is in use.

```sh
./dev build vive nativeC surfaceCompiler collectionCases
./vive edit inspect surface/tests/context/scoped-recovery/reader.vive --entry worker
./vive inspect surface/tests/context/scoped-recovery/reader.vive worker line:28
python3 -m unittest surface.tests.component.test_scope_origins surface.tests.component.test_scope_origin_partition surface.tests.component.test_scoped_recovery
```

The tests replace the checked worker body in temporary copies of three
callers. They compare the [13 histories](HISTORIES.json) before and after
the edit. Reference uses a scripted provider. An independent C observer
tracks the opened file, finalization and caller output.

## Earlier recovery study

The following notes cover the [draft task](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/context/scoped-recovery).

This independently specified, informed development task passes its
[Source/Core prerequisites](results/prerequisites-summary.json) and
[bounded runtime qualification](results/runtime-summary.json). At `03912cf88`,
all 662 commands validate: 97 Reference and 193 native O0/O2 observations, with
all 37 owned executables retired. The process exited successfully. Actual editor
transactions and agent costs remain unrun. The earlier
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
gap with historical S12 coverage, not newly qualified coverage. Native rows now
check ordered events, counts, the exact opened FILE/token, liveness and output
sentinels. The literal semantic owner O is distinct from that physical evidence;
Reference records do not measure native FILE events.

Keep before/after editions distinct. The shadow neighbor has its own run-body
edit, rather than a private worker. The separately authored, admitted Core control
uses shared settlement and trap-unwind helpers; generated Surface Core is not the
comparison arm. Its informed authorship and different static guarantees remain
explicit. Typed Result2 ABI/grant controls and two admitted wrong-behavior
comparisons pass in the runtime gate.

Both initial failed attempts are retained alongside the successful campaign;
download, standard restore and bounded saved inspection match all 2,147 selected
evidence files. The [captured observation positives](../scope-origins/captured/SOURCE.md)
pass separately. The [additive typed-owner refusals](owner-misuse/results/summary.json)
also pass eight separate actors at `340fc3fc0`, including Source normal/-O and
Core rejection after consumption. Thirteen causal groups and actual mixed-body
editor transactions remain next. A focused view follows only
complete 16 KiB reply admission and exact dependency association. Full teaching,
tools, failures, repairs and verification count toward any later cost result.
Minimum 2× remains open.

## Informed source candidates

[Task explanation](TASK.md), [candidate notes](CANDIDATE.md), the braced
[worker body](worker.body) and [shadow body](shadow.body) are authored suggestions,
with complete [main](candidate-main.vive), [wrapper](candidate-wrapper9.vive) and
[shadow](candidate-shadow.vive) source files. Their
[mechanical inventory](candidate-inventory.json) checks literal splicing only;
ordinary admission now passes, while actual tool transactions remain unrun. Original seeds remain in
`../scope-origins/`.

The [Core factoring outline](CORE-CONTROL.md) is accompanied by
[complete admitted controls](core-controls/README.md), with their informed authorship
and static-parity limits preserved. [Accounting](ACCOUNTING.md) defines what a later task must charge;
no paid requests or efficiency measurement has run.
