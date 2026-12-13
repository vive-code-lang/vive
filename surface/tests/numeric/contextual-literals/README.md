# Contextual operation-literal overflow correction

The [program](candidate.vive) uses two operation constants outside
`Small`. Zero times either large operand still fits. A sum or product
that overflows the word or leaves `Small` traps.
Run the [word tests](../full-word/README.md) for the current replay.

## Earlier qualification

A real Source lowering defect returned success0 for Small0..10 `n+U` at n=1
and `n*2^63` at n=2. Both must trap. Operation literals need not be independently
stored values of their contextual domain, so that domain alone did not bound
the literal. Core Reference and native faithfully executed the wrong emitted IR.

The six-line correction conservatively includes actual compile-time integer
constants in each operand's bound before deciding whether physical carry or
high-product checks are unnecessary. It handles both literal positions without
banning valid zero products or changing fitting-constant code. The [research note](../../../../docs/research/operation-constants-and-value-bounds.md)
records the validity/representation distinction for future analyses.

## Frozen informed regression

The [contract/manual ten cases](CASES.json) at `e2675b235` precede the fix.
Independent [authored Core](direct-core.vive) and five-method Source harness at
`75e676a7c` preserve Small APIs, actual literals and stored-value refusals. This
is a separately informed post-model cohort, not old full-word/division evidence.

| Gate | Reference | Native O0/O3 |
| --- | ---: | ---: |
| Authored Core, positive | 10 | 20 |
| Pre-fix Source, both styles, negative recording | 20 | 40 |
| Fixed Source, both styles, positive | 20 | 40 |

The negative recording contains 12 Reference and 24 native manual mismatches:
six wrong histories per style. It is never counted as conformance passes.
Fixed Source has zero mismatches; zero products remain valid0. Fresh public C
pointer/status checks preserve actual output activity. All six fitting-constant
Core/API byte controls and Small public APIs remain exact. No new Rust, portable
product or Core campaign is implied.

Focused Source tests pass 59 normal/45 optimized methods, and 77 unit methods.
Four separately observed CLI Reference probes confirm the two former wrong
successes now trap while both zero products still succeed. Keep those probes
separate from the frozen ten-row cohort.

The first candidate artifact-directory guard prevented overwriting baseline
Source outputs and stopped before Reference/builds. Only its directory prefix
was corrected; exact baseline files were copied into a fresh reviewed directory,
with no baseline rerun, Source/value/production repair or oracle change.

[Runtime](runtime.py) and [saved inspection](review_saved.py) retain positive Core,
negative pre-fix Source and positive fixed Source separately. Exact original
producers, defects, working files, Core/C/output reports and compatibility data
are retained in the verified release linked below. Post-qualification helper
portability edits add no target replay claim.

All 44 recorded outputs retired 128,816 summed logical bytes; allocated blocks
were not measured. No Cargo/new Core build; shared Core Lean cache remains active.
This corrects existing S-NUMERIC-001 within draft129/contract140. Core source/ABI,
wire/default/count/capacity and grammar are unchanged. No universal Source/native
proof, performance/deployment win or whole-agent minimum2× follows.

[Verified release retention](EVIDENCE-20261112.md) preserves these exact producing runs.
