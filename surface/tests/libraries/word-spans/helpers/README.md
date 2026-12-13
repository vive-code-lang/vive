# Borrow a window across a helper call

Each pair of bounds applies to the current window. After a call the parent remains usable, including when the returned case is `Err`. See [the client](window.vive).

```vive
pub fn nested(xs:span, a b c d i:u32):Read => r.read_part(xs[a..b], c, d, i)?
```

Run `python3 -m unittest surface.tests.component.test_word_span_helper_windows` from the repository root. It replays the [recorded cases](CASES.json) through the current compiler. See [word spans](../README.md) for the host call.

## Original qualification

The following results and restrictions apply to the revisions named in the study.

Endpoints and geometry are checked before later arguments. A private checked
frame opens the child only after those arguments finish, invokes the ordinary
helper and releases the child before propagating success or trap. Nested windows
are relative to the immediate parent. An encoded Result.Err is helper success;
the frame never decodes outcomes. Existing flattened copyable inputs/results
remain live on both private helper exits. Source-only bodies need no provider.

Affected inline requests use actual shared procedures. Provider adapters and
helper frames share naming, adapter/slot/line budgets and source mappings.
Unaffected entries and provider output/maps remain unchanged. Core uses existing
span.open/call/drop operations; bracket actuals remain byte-only.

| Executed cohort | Reference | Native O0/O3 | Separate NULL-empty |
| --- | ---: | ---: | ---: |
| Handwritten Core baseline | 16 | 32 | 2 |
| Both requested Source routes | 30 | 60 | 4 |

The [independent packet](CASES.json) contains twelve normal histories. Three
separate controls deliberately adopt the exact historical helper source, test
a provider-free false-Bool helper and reuse the earlier whole-root read tape.
Core adds one open-refusal actor; it is not a Source history. Eleven APIs were
authored independently before Source execution. Inputs exercise Bool/scalar,
two/three/four-word outcomes, copyable outcome inputs, nonzero origins, nested
geometry, parent reuse after Err0/Ok, helper-domain traps and argument ordering.
Backing data stays unchanged; failed host calls preserve output sentinels.

Core held `eef5333df`; Source held that revision plus the retained three-file
compiler patch and separately authored candidates. Captured Core tools stayed
unchanged; no Core rebuild/source/ABI/review-lock change occurred. The original
Core reader stopped before any target command on an optional label field;
the corrected reader changed no policy, provider or behavior expectation.
The [diagnostic record](DIAGNOSTICS.md) preserves this and the separate smoke
metadata failure. Corrected smoke passes normal/-O, including eleven APIs,
22 products/maps and sixteen unchanged provider/whole-root comparisons. Twenty
combined component methods pass normal/-O; 43 adjacent methods and 81 units pass
normally. Paired draft141 / contract152 passes static generation/checks.

Both cohorts retire their owned native executables after observations. Shared
active Lean caches remain for current consumers; no Rust outputs were created.
[Normal editor histories](tools/README.md) pass four cases/sixteen CLI calls at
`75bbe2617` with their saved producer/packet; no post-edit runtime. The original
overbroad inspect expectation is retained as a failed, separately corrected run.
[Retained evidence](EVIDENCE.md) restores 955 verified members and passes saved
inspection without rerunning target programs.
This bounded single-root, standalone readonly profile adds no stored/escaping/
mutable views, imports, generic lifetime system or host capability. Ordinary
trap cleanup does not establish Fault finalization, native refinement, speed,
deployment-size improvements or the minimum whole-agent token target.
