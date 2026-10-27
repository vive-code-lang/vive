# Exact private outcome inference

This corpus was frozen before implementation. It extends the existing monomorphic
private scalar inference to **copyable closed outcomes**, using the same syntax.
The candidate can omit a private input annotation when exact calls, typed local
bindings or an explicit return contract determine that input's nominal contract.
It does not infer an outcome from constructor spelling alone, choose among
same-layout nominal types or turn one function into a polymorphic definition.

`program.vive` removes only private outcome parameter annotations from the existing
parameter program. The unchanged 176-case oracle in `../../parameters/cases.json`
must still hold. Independent additions in `cases.json` cover return constraints,
aliasing, typed bindings, call chains, named/empty alternatives, parameter snapshots
and lexical shadowing. Replay both declaration orders; order must not select a
different contract or change acceptance.

Conflicting exact contracts, unconstrained inputs and ambiguous constructors must
refuse. Public inputs, Core binding inputs and opaque-owner access modes remain
explicit. Do not infer owners or owning outcomes. Preserve the original historical
unannotated-parameter refusal record and mark its specific now-resolvable source
as promoted, rather than rewriting old evidence.

Before adoption, run actual Surface → Core → reference/native observations with
inline/shared emission and Clang/GCC at O0, O2 and sanitizers. Include both accepted
argument-swap/alias mutations from the original parameter corpus, and compare
emitted Core with the explicitly annotated control. Count the complete source,
not just the deleted parameter lists. Inference removes repeated facts, not checks,
resource duties or independent behavioral validation. Whole-agent efficiency and
the minimum 2x Surface/Core gate remain open.

The implementation should solve only bounded exact constraints. Constructors need
an already determined context; matching alone does not select a nominal outcome.
No search through candidate libraries, widening, implicit conversion, generics,
new runtime root or ABI change is part of this experiment.

The source/case freeze is `c4eb1e2`; implementation is `48d14d7`, with the
redundant-pass removal at `252d370`. Both the initial and optimized Clang/GCC
cohorts pass **384 reference / 1,152 native observations per compiler**, sixteen
source refusals, the historical promotion and both admitted mutations. Each
compares all ten explicit/inferred Core outputs exactly. The first attempted
replay stopped on a harness assumption about old case IDs; fixing the harness
preserved every literal expectation. The [evidence](../../../../docs/spec/results/surface-outcome-inference.json)
keeps both successful cohorts and their actual source/tool bases separate.

143 unit groups and fifty earlier emission/map comparisons pass. A replacement
assignment does not establish a missing parameter's entry contract. Exact
discovery stops when no facts change or every input is resolved, under a hard
64-pass limit; the ordinary checker still validates all uses, conflicts and
custody. Finite tests do not prove general inference or native correctness.

```sh
python3 surface/tests/inference/outcomes/replay.py --lake /path/to/pinned/lake \
  --cc clang --artifacts /tmp/vive-outcome-inference --report /tmp/vive-outcome-inference.json
```

Repeat with GCC and a fresh artifact directory. Core tools for the recorded runs
were built at `6b6ee9f`; later incoming compiler work is not a new local execution.

## Complete cost

The complete program uses **469 versus 488 cl100k tokens**, or **470 versus 490
o200k tokens**: about 4% less source. Neither hidden helpers nor a new source
spelling produces that reduction; exact repeated parameter facts are inferred.
This is one Surface-to-Surface development comparison, not a minimum 2x gate pass.

The [cost report](../../../../docs/spec/results/surface-outcome-inference-cost.json)
also records seven warm in-process checker batches. Inference costs additional
checking CPU; these numbers exclude startup, Core admission and native compilation
and do not establish production compile speed. Reproduce both measurements with:

```sh
.venv/bin/python surface/authoring/outcome_inference.py --check-cost \
  --report /tmp/vive-outcome-inference-cost.json
```
