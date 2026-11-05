# Literal positions without an application domain

This contract for [issue #72](https://github.com/vive-code-lang/vive/issues/72)
was frozen before the checker or lowering change. Normal Source now implements
its contextual endpoints, with finite full-flow qualification below. S-LIBRARY-003
is the normative reference. The [literal corpus](literal-positions.json) keeps historical
admission separate from intended candidate admission and independent runtime
answers. Existing normal-byte receipts retain their original pins.
The [ordering corpus](literal-ordering.json) separately freezes complete Source
programs, native and pure-model providers, and literal effect traces.
The later [Fault holdout](position-faults.json) freezes six additional histories
before literal implementation: ordinary outcomes, window preflight refusal,
exact Reference Fault and ignored-result Fault. It is separate from the
41-program current-admission report.
Seven [manually authored Core entries](position-controls.vive) and ten
[literal histories](position-controls.json) independently exercise existing
offset/count admission, guard edges and word-width boundaries. These are Core
controls, not additional generated Surface cases.
The [mutation freeze](position-mutants.json) adds one later arithmetic holdout
and six intended wrong translations before implementation. Its three literal
answers distinguish an invalid intermediate from a valid final index. Two
mutants preserve pure return values but change native effect order; the freeze
requires native detection and explicitly expects no pure-Reference detection.
The later [normal-tool holdout](position-tools.json) freezes direct/imported
zero-scalar-input entries, exact pre/post-edit answers, stale revisions and an
unrepresentable edit before its receiver runs. Its test-only bridge calls the
actual zero-word C export through the generated declaration; it adds no Source
parameter or production runtime layer.

## The narrow rule

At either endpoint of a call-local read-only byte window, a syntactic integer
literal denotes an exact nonnegative byte position. Parentheses do not change
that classification; decimal, hexadecimal and separator spellings use the
existing lexer. This does not infer an application domain or introduce a
first-class position type. The literal cannot escape its endpoint context.
The candidate applies to normal Source only; raw controls and the historical
internal byte profile retain their existing explicit selection and rules.

An endpoint literal must fit `0..18446744073709551615`, the current Core word
operand. Core's parser checks this limit in `Vive/Frontend/Bank.lean`; it is a
lowering bound, not a universal Surface integer default or a claim that such a
live buffer exists. A larger literal rejects before emission without wrapping
or truncation. The existing 64-character parsing budget applies independently.
Negative positions have no new syntax. Ordinary arithmetic literals retain the
scalar-0 budget `0..4294967295`.

Each nonliteral endpoint remains an ordinary expression with its own determined
numeric domain. A bare literal does not force the other endpoint into that
domain, nor give an unresolved expression a type. Different already determined
numeric domains can describe positions independently. `last + 1`, `N(0)` and
even the constant expression `0 + 1` keep normal nominal-domain inference,
intermediate range checks and arithmetic limits. This experiment adds no
constant-expression evaluator, implicit widening or default numeric domain.

## Evaluation and refusal

Evaluate call arguments in Source order. At the window argument, evaluate and
snapshot its first endpoint, then its last endpoint, exactly once. Keep every
domain check of a nonliteral expression at its ordinary evaluation point. Then
check `first <= last <= input extent`, derive `last - first`, and continue with
later arguments. The provider is entered only after all arguments succeed.

Logical range failure remains a runtime window refusal, including a descending
pair of representable literals. This deliberately preserves the current
window-checking sequence; it does not turn surrounding effects into compile-time
work or promise a static range solver. Constant-invalid domain expressions and
unrepresentable endpoint literals still reject during checking. An empty window
at the end is valid; an empty window beyond the end is not. Bounds describe
endpoints, never an offset/count pair.

Before-entry refusal produces no provider `Err` payload and runs no provider
effect. Ordinary `Err`, Source/domain traps and Core Fault stay distinct. Ignoring
a result cannot skip its selected-payload guard. Native false preserves caller
output sentinels; input bytes remain unchanged. Host storage liveness, pointer
range validity, exact grants and synchronous nonretention remain the existing
host obligations. Test huge positions on tiny guarded buffers without creating
a forged maximum-size view.

## Independent qualification

Freeze literal answers before changing admission. Run the actual current CLI
first, then qualify candidate check/API/context, inline/shared emission and
both body editors with fresh source/provider revisions. Refused emission must
leave no new Core or map product. A successful Source check is not Core admission.

The current-admission receiver requires clean guarded source, a new output
directory and a recorded build whose Core sources match:

```sh
.venv/bin/python surface/tests/libraries/borrowed-bytes/syntax/check_positions.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --freeze fcee7257d --diagnostic-freeze DIAGNOSTIC_FREEZE --phase baseline \
  --artifacts .local/positions-current
```

It checks both provider models, all frozen current Source successes/refusals,
inline/shared emission, refused product absence and actual emitted Core admission.
It executes neither Reference nor native code and does not enable the candidate.
`baseline` names the historical preimplementation boundary and must use that
compiler revision. Use `--phase candidate` for the new admission expectations;
the phase flag never enables a compiler feature.
For the later [Source helper extension](../helpers/README.md), add
`--adopt-helper-windows` with `--phase candidate`. This applies the exact
recorded normal-helper refusal supersession while preserving the original corpus.
Its current replay has 60 emitted Core admissions; the historical literal-only
qualification below retains its original 58.
The [explicit diagnostic correction](position-corrections.json) preserves the
initial failed receiver: unary minus is recognized but unsupported (`S_UNSUPPORTED`),
rather than unrecognized syntax. Freeze that correction at the supplied Git
revision. The original corpus and every literal runtime answer remain unchanged.

### Current admission result

Clean receiver `ef9eb8992`, with Core tools built from unchanged `250fc0eaf`
sources at `00f3cff2e`, passes all 41 programs: nine Source successes and
32 expected Source refusals. Its 144 process receipts retain both emitters,
eighteen actual emitted Core admissions and both checked ordering providers.
The [complete lossless report](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/syntax/position-current.json.gz)
is 339,708 bytes before compression and 14,526 bytes in Git. Four evidence-test
groups reject missing work, changed source/diagnostics/maps and false runtime
or Source-check authority. [Tool versions](../../../../../docs/research/results/borrowed-byte-calls/syntax/position-current-tools.json)
are separate receipts collected after that receiver, not extra observations.

The first `ba3ab8cc2` run remains failed after 27 completed cases and twelve
Core admissions because of the unary diagnostic mismatch. The correction
supersedes that expectation explicitly; it does not relabel the failed run.
No candidate Source form, Reference history or native history is qualified by
this current-admission result.

The separate `run_positions.py` receiver executes the selected frozen histories:

```sh
.venv/bin/python surface/tests/libraries/borrowed-bytes/syntax/run_positions.py \
  --phase baseline --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --freeze fcee7257d --fault-freeze 34c687c02 --control-freeze 37870a83f \
  --artifacts .local/positions-baseline-runtime
```

`baseline` requires the currently admitted forms; `candidate` requires the frozen
candidate forms and fails while they are unsupported. Neither option changes
the compiler. The native observer checks its own untouched-output, deliberate
false-publication, trace-capture and invalid-input controls first. Both emitters
then execute Source histories; manual Core controls retain separate counts.
Foreign ordering leaves require the exact declaring-module grant. Reference
uses an explicitly separate pure provider and checks exact modeled Faults;
it does not simulate a native foreign effect trace.
The initial runtime attempt at `8c68ae654` remains failed: its observer compared
the semantic Fault object directly with Core’s current source-located string.
The repaired observer resolves specialized names through exact original source
anchors, using the existing word-Fault validator. It checks the complete source
procedure/location set and exact diagnostic; the frozen Fault answers are unchanged.

### Qualified preimplementation runtime baseline

Clean receiver `a6252b9dc` passes 54 generated-Source Reference observations and
324 native observations, plus ten Reference / sixty native histories from the
manual Core controls. Twenty-four observer controls pass first. Both emitters,
O0/O2/fatal ASan/UBSan, both guard-page edges, native traces, unchanged input
bytes, false-output sentinels and exact source-anchored Faults are covered.
All 29 generated/manual programs admit through current Core.

The [lossless retained bundle](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/syntax/position-baseline-runtime.json.gz)
contains 649 process receipts and all 29 actual Reference input tapes, with
Source, provider, emitted Core/map and C export evidence. It occupies 43,589
bytes compressed. Four corruption-test groups reject missing histories or
inputs, altered answers/traces, weakened sanitizers, erased/mislocated Faults
and false candidate-phase claims. The first runtime attempt stays failed.

This qualifies the preimplementation forms only. New literal-only windows,
mixed-domain literals and wide constants still need fresh candidate
qualification. The manual wide controls establish existing Core
behavior, not generated Surface support or a new performance result.

After merging target-neutral Core `18f3eb4ae`, fresh tools and receiver
`fcd371bfd` repeat the complete 54/324 Source and 10/60 manual histories,
24 observer controls and 29 admissions. The [separate merged-Core bundle](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/syntax/position-merged-runtime.json.gz)
retains all 649 commands and 29 Reference tapes. The original receipts keep
their earlier source/tool pins; no result is relabeled by the merge.

For each admitted runtime case, retain the actual Source, generated Core/map,
Core admission, Reference execution, C export, and native O0/O2/fatal-ASan/UBSan
execution with input at both guard-page edges. Keep the independently authored
provider and manual Core control separate from the Surface emitter. Reuse the
existing malformed-payload and Fault controls without changing their oracles.

Add a separate effectful ordering family with independent literal traces:
preceding argument, first endpoint, last endpoint, later argument, provider.
Exercise failure at each point and nonexecuted branches. A pure Reference
provider establishes value/refusal behavior; real foreign effects need their
separate native adapter evidence. Do not claim a Reference foreign trace when
that executor rejects foreign leaves.

Admit and detect deliberate wrong translations: truncate a large literal, use
an endpoint as a count, omit the extent check, bypass an intermediate domain
guard, enter the provider before window validation, or evaluate a later argument
too soon. Keep semantic mutants that Core rejects distinct from admitted mutants
that the behavior oracle catches.

Actual semantic adoption requires paired S-LIBRARY-003/VC-005 review, an explicit
compatibility disposition and generated readers. Core's word/window rules and
host ABI need no new instruction or transport. Source-only token savings are a
development measurement; this freeze establishes no whole-agent efficiency,
runtime speedup, smaller deployment or native-refinement proof.

### Qualified normal Source extension

Implementation `02756c430` admits contextual literal endpoints through the
normal read-only profile. The [adoption record](position-adoption.json) explicitly
supersedes one old normal refusal; raw/internal controls retain it. Both paired
references describe the rule at draft.77/contract88. Jeff's later native-module
selection and private assembly capabilities retain their separate authority;
Surface adds neither an assembly instruction nor a trust grant.

Fresh tools and receivers at `9a6597e58` qualify the integrated state:

| Gate | Complete retained result |
| --- | --- |
| [CLI admission](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/syntax/position-asm-admission.json.gz) | 41 programs, 184 commands, 58 actual Core admissions |
| [Runtime histories](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/syntax/position-asm-runtime.json.gz) | 118 Source Reference / 708 native observations; ten / sixty independent manual Core histories; 24 observer controls; 79 admissions |
| [Admitted wrong translations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/syntax/position-asm-mutants.json.gz) | Six mutants; 12 Reference / 72 native observations; four Reference and six native detections |
| [Normal tools and zero-word exports](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/syntax/position-asm-tools.json.gz) | Direct/imported check, API, context and both editors; 32 Reference / 192 native observations; six stale and two invalid-edit refusals |

Native execution covers O0, O2 and fatal ASan/UBSan, both guard-page edges,
unchanged input bytes, false-output sentinels and exact native effect traces.
Pure Reference separately checks values and exact source-anchored Faults; it
cannot detect the two trace-only mutants. The test-only zero-word bridge calls
the generated declaration directly, adding no production ABI argument.

The reports preserve every process receipt and actual Reference input tape.
Thirteen retained-evidence test groups include corruption controls. All 1,090
Python tests and 226 Core conformance fixtures pass at the integrated revision;
the Core run also covers 23 bounded oracle inputs, 47 native storage programs
and four Rust-host inputs. Earlier candidate reports at `02756c430`,
`2483a5aa6` and `5e99a5c09` remain separate, as do both historical baselines.
None is relabeled as a newer execution.

This closes the bounded literal-position investigation, not the access-derivation
spelling candidate or the broader whole-agent gate. Nonliteral domain checks,
logical window refusal, existing host obligations and the normal connector's
other scope limits remain unchanged.
