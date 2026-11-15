# Maintaining the Vive specifications

Vive has one paired language reference: [Surface S0](../../surface/spec/SPEC.md) and [Core C0](../../core/spec/SPEC.md). Each has a committed, generated `SPEC.html` beside its Markdown source. Shared contract IDs, a compatibility manifest, a reviewed Git revision and executable fixtures keep the references aligned.

The pair is a living draft. Surface S0 specifies a concrete source candidate and its bounded scalar-0 development implementation; Core C0 describes implemented profiles and explicitly separate models/APIs. Scalar source now lowers automatically through ordinary Core admission and native C. Matching editions or passing document checks must never be reported as general compiler compatibility.

## Choose the change path

For an editorial change, edit the authored Markdown, preserve rule IDs and semantics, then regenerate and check both HTML editions. For a language or interface change, follow [A change to either language](#a-change-to-either-language), review both references and the compatibility manifest, and run the affected conformance cases. Refresh the source lock only after deliberately reviewing changed interface source. For reader CSS, JavaScript or navigation changes, also run the browser checks.

## Files and authority

| File | Responsibility |
| --- | --- |
| `surface/spec/SPEC.md` | Candidate source grammar, values, outcomes, resources, concurrency and lowering obligations |
| `surface/spec/grammar.ebnf` | Canonical grammar included in the Surface reference |
| `core/spec/SPEC.md` | Actual source profiles, operations, admission, modeled execution and native/host boundaries |
| `docs/spec/compatibility.json` | One edition/revision, 20 shared VC contracts, target profiles, all 42 recovered-feature mappings and conformance fixtures |
| `docs/spec/sources.lock.json` | Reviewed Core Git revision, interface paths and review reason |
| `docs/spec/CHANGES.md` | Edition changes, compatibility impact and migration notes |
| `assets/spec/` | Shared reader CSS/JS, diagrams, conceptual GIF and static alternatives |
| `scripts/specs.py` | Deterministic generation, parity/source/link checks and executable Core conformance |
| `scripts/spec_grammar.py` | Grammar notation/recognition probe for S0 examples; no semantic checker or lowering |
| `scripts/spec_browser_check.cjs` | Real-browser reader, theme, responsive, offline, motion and keyboard checks |

Authored Markdown and the canonical EBNF define this draft's rules. Generated appendix blocks mirror the shared manifest, resource catalogue, recovered features and source inventory. Edit those sources, then rebuild; do not edit generated HTML or appendix bodies independently.

If source, text and tests disagree, record a defect and resolve the intended behavior explicitly. Neither an accidental implementation behavior nor an unimplemented prose promise silently wins. Retain a regression test and update the affected contract. This follows the [editorial practices reviewed for the project](RESEARCH.md).

## Normal commands

From the repository root:

```sh
.venv/bin/python scripts/specs.py --write
.venv/bin/python scripts/specs.py --check
.venv/bin/python scripts/specs.py --conformance
python3 -m unittest discover -s surface/tests -p 'test_*.py' -v
python3 surface/tests/integration.py --report /tmp/vive-surface-tests.json
python3 surface/tests/exports.py --artifacts /tmp/vive-surface-exports
./vive docs --build-only
.venv/bin/python scripts/check_site.py
./vive docs --port 8787
```

The local browser routes are `/surface/spec/SPEC.html` and `/core/spec/SPEC.html`. The committed HTML files also open directly from disk, with local styles, fonts, diagrams and reader controls. Optional research/source links remain ordinary references; the reader needs no CDN, account or network service.

`--check` rejects stale generated Markdown blocks/HTML, mismatched editions or rule sets, missing evidence/feature/resource mappings, grammar defects and broken local links. Git records source identity; the review record identifies the inspected revision and paths without computing source hashes. Review interface changes and preserve the SSH worked example when updating that record. Document checks do not establish source equivalence or claim that a Surface program has been semantically checked.

`--conformance` additionally uses the public Core executables for positive/rejection fixtures, bounded numeric oracle cases, storage examples, host export rejection and native Rust host execution. The [storage boundary replay](../../core/spec/storage/README.md) checks literal lookup and division, map refusal/fault prefixes, synchronous reborrows and physical C alias admission. Packed-byte read/write and signed-word suites cover their reference and native paths, including forced portable implementations, read-only writer rejection and invalid widths. The local C packaging fixture links two independently granted source modules to one host provider, runs success and refusal, and checks selective entry placement across all leading option orders. Foreign-cursor checks distinguish source acceptance from declaring-module authorization, compile the admitted C object and verify that reference execution rejects the foreign leaf. They do not execute its provider; the real-file fixture in `core/bench/foreign/check.py` is a separate Linux run. It needs Core's pinned Lean toolchain and the relevant native toolchain. It fails clearly if those tools are unavailable; it never turns a skipped run into a pass. The JSON report states which profiles were exercised and which connectors remain pending.

The original same-layout frame counterexample is a negative declaration fixture: two explicit states of one frame cannot name the same live-field membership. A separate positive structural fixture performs raw cleanup and calls an implicit-full finalizer with one declared state. This preserves the limit of the rule: unique explicit layouts do not establish nominal custody or a required terminal action. The built-in transaction, typed resources and separate custody/instance models keep their stronger, distinct contracts. Earlier known-gap observations remain historical evidence in Git.

The Core conformance run also exercises ordinary refusal propagation, owner transfer/disposal and source-located rejection controls. Its storage-growth suite checks 27 reference/native outcomes with forced relocation, overlapping sparse flags, allocation refusal and active-loan rejection. The call-window suites exercise nested/restored byte views, empty and overflowing ranges, refusal/fault effects, parent authority, guarded native memory and the actual PNG filter leaf on offset windows. Callable Surface word exports have their own reference/Rust gate and report; that route does not replace standalone executable admission or establish a richer host connector.

Resident-key checks exercise named private-field read grants, nested loan lifetimes and rejected visibility/mutation cases. The call-bounds weave compares selected and fallback calls against an independent model, including clamping bypasses, shortened storage, owner replacement and partial writes. These are selected functional checks, not timing measurements or general native-refinement proofs.

Cursor-vacancy holdouts compare forty actual histories with an independent owner
model and the Reference interpreter. Native and sanitizer runs additionally check
exact allocation tokens and drop order when holes are spent, branches join,
another cursor changes, or a call fills the last hole. They retain refusal and
custody checks independently of optimizer decisions; allocation denial has its
separate storage-growth fixture.

The script accepts `--lake PATH` for a standalone Lake installation. Build the required executables from `core/` first, or let the harness build them with the configured Lake. Do not use the independent `proofs/lean/` toolchain as a substitute.

## A change to either language

1. Read both affected VC rules, the current manifest and project-board claims. Agree any cross-owner interface work before editing it.
2. Identify whether the change affects meaning, outcomes, custody, dependencies, validity, mobility, public visibility, host transport, admission or target availability. Record the affected VC/SF IDs.
3. Update the implementation and its independent accepted/rejected examples where applicable. For a proposed Surface-only feature, keep its connector status pending and define the intended Core admission obligations.
4. Update both specifications in the same logical change. If the companion text needs no semantic change, record that compatibility conclusion in `CHANGES.md`; do not manufacture a claim that its implementation changed.
5. Update the shared manifest, profile support and conformance cases. Required information cannot disappear to shorten the source. A newly supported adapter needs its real behavior and trust boundary documented.
6. Review changed interface files before refreshing their lock. The lock records a review, not a proof or an automatic endorsement of arbitrary new source.
7. Rebuild both HTML editions, run static and affected executable/browser checks, and publish their exact scope. Commit intended source and HTML only; keep builds, private credentials and screenshots out of Git.
8. Push on `main`, preserve incoming work and send the mandatory verified broadcast with the contract revision, checks and remaining integration limits.

## Source review and revisions

After reviewing interface changes, refresh the lock deliberately:

```sh
.venv/bin/python scripts/specs.py --refresh-lock --reason "Reviewed VC-013 export admission and both outcome fixtures"
.venv/bin/python scripts/specs.py --write
.venv/bin/python scripts/specs.py --check --conformance
```

Refresh records the current Git revision and review reason in the source inventory, manifest and Surface checkpoint. It does not compute source hashes, inspect uncommitted work, repair semantics or replace fixture review. Compare the intended Git revisions before recording a review, and keep the source-path inventory current. Compiler placement/optimization internals outside the public boundary may change without a spec rule change; relevant behavior still must conform.

The manifest's edition identifies the paired reference. `contract_revision` increases when shared observable contracts change. A breaking source/API/behavior change also advances the edition and includes migration notes. Editorial corrections with unchanged contracts may retain the revision. Stable IDs are retained; superseded IDs need a redirect/disposition rather than silent reuse.

## Conformance levels

| Level | Evidence required | What it does not establish |
| --- | --- | --- |
| Editorial parity | Same manifest/VC set, complete mapping, current generated files and source review | Runtime behavior or a working Surface compiler |
| Core fixture conformance | Actual public checker/interpreter/export/native outcomes for declared cases | Every program, scheduler, platform or driver |
| Surface connector conformance | Real Surface source translated into retained Core; independent behavior and rejection checks | Automatic inheritance of every Core theorem |
| Formal/native correspondence | A named theorem or independent native validation covering the exact translation/adapter | Unrelated profiles or full database parity |

The current pair has editorial parity, selected Core fixture evidence and separately recorded scalar-0 Surface integration. The Surface harness builds the pinned Core tools and compares actual generated Core/reference/native output with independent expectations at `-O0` and `-O2`, including edit/mutation controls. Broader Surface connectors remain pending. A historical Core fixture report is not a fresh Surface integration result; each report records its Git provenance and exact scope.

The reverse-map gate adds `core/bench/byte-map/reverse.py`: reference outcomes, rejected reverse in-place and repeated mutable actuals, plus native and forced portable-endian runs under ASan/UBSan. It covers whole-range refusal, widening/narrowing, visitation order, captured words, allocation/disposal effects, completed output prefixes and nested windows. The recorded source inventory includes the separate JoinPlan study; this harness does not execute that study or establish general C-renderer refinement.

## Editorial and visual rules

Write precise, connected prose. Give each construct its syntax, static conditions, dynamic behavior, outcome/ownership policy, example and implementation boundary. Keep rationale and experiment history outside normative rules. Use terms consistently and link definitions. Avoid promising performance from syntax or model proofs.

Preserve Golden Swing/Yuzu, the self-hosted Bricolage/Source Sans/Source Code typography and both themes. The reader's primary job is finding and reading a rule. Diagrams are explanatory; the GIF is conceptual, not a recorded compiler run. Keep static alternatives, explicit motion controls, keyboard navigation, readable code/tables, print layout and small-screen access. No runtime web framework or remote font is required.
