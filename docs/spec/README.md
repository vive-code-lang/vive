# Maintaining the Vive specifications

Vive has one paired language reference: [Surface S0](../../surface/spec/SPEC.md) and [Core C0](../../core/spec/SPEC.md). Each has a committed, generated `SPEC.html` beside its Markdown source. Shared contract IDs, a compatibility manifest, a reviewed Git revision and executable fixtures keep the references aligned.

The pair is a living draft. The [CPU profiles and compatibility policy](CPU.md) describe source, native ABI and project support on Linux and macOS. Both value functions and logical place procedures lower through Core. The formal models and traversal API have separate boundaries. Matching editions establish editorial consistency.

## Choose the change path

For an editorial change, edit the authored Markdown, preserve rule IDs and semantics, then regenerate and check both HTML editions. For a language or interface change, follow [A change to either language](#a-change-to-either-language), review both references and the compatibility manifest, and run the affected conformance cases. Refresh the source lock only after deliberately reviewing changed interface source. For reader CSS, JavaScript or navigation changes, also run the browser checks.

The executable implementation of this development profile uses the [Lean Surface frontend](../../core/Vive/Surface/Frontend.lean) and the [Core checker](../../core/Vive/Core/Check.lean). The [independent grammar probe](../../scripts/spec_grammar.py) recognizes examples for the document checks. Run actual compiler and native tests separately when qualifying a language or implementation change.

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

Set `VIVE_SPEC_RESULTS` to keep the fixture and browser reports and screenshots outside Git. Run these commands from the repository root.

```sh
export VIVE_SPEC_RESULTS=$(mktemp -d)
make specs spec-check spec-conformance PYTHON=.venv/bin/python
.venv/bin/python scripts/specs.py --cpu-conformance /tmp/vive-cpu.json
./dev build
./dev check surface
python3 surface/tests/cross_layer/integration.py --report /tmp/vive-surface-tests.json
python3 surface/tests/cross_layer/exports.py --artifacts /tmp/vive-surface-exports
./vive docs --build-only
.venv/bin/python scripts/check_site.py
./vive docs --port 8787
```

The local browser routes are `/surface/spec/SPEC.html` and `/core/spec/SPEC.html`. The committed HTML files also open directly from disk, with local styles, fonts, diagrams and reader controls. Optional research/source links remain ordinary references; the reader needs no CDN, account or network service.

`--check` rejects stale generated Markdown blocks/HTML, mismatched editions or rule sets, missing evidence/feature/resource mappings, grammar defects and broken local links. Git records source identity; the review record identifies the inspected revision and paths without computing source hashes. Review interface changes and preserve the SSH worked example when updating that record. Document checks do not establish source equivalence or claim that a Surface program has been semantically checked.

`--conformance` runs the selected executable fixtures through the public Core tools. The maintained case catalog and commands live in [`scripts/specs.py`](../../scripts/specs.py); individual studies retain their own receipts, including the [storage boundary replay](../../core/spec/storage/README.md). Use the JSON report to identify the profiles actually exercised. A missing tool is a failure, not a skipped pass. Conformance is finite functional evidence; it does not establish timing, general native refinement or a broader Surface connector. The separate Linux foreign-provider run is [`core/bench/foreign/check.py`](../../core/bench/foreign/check.py).

`--cpu-conformance REPORT` builds the CPU tools and runs the value, storage, provider, task, package and editor clients listed in the manifest. It saves each status and output even if another case fails. The historical scalar-0 receipts remain separate. A run using an exported tree without Git metadata reports no Git base.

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

The Core reader links to the frozen Git tree from its source appendix.
Individual paths open local files when available; those local files may have
changed since the recorded review. The editorial check reports the locked
revision, not a new review of the current checkout.

The manifest's edition identifies the paired reference. `contract_revision` increases when shared observable contracts change. A breaking source/API/behavior change also advances the edition and includes migration notes. Editorial corrections with unchanged contracts may retain the revision. Stable IDs are retained; superseded IDs need a redirect/disposition rather than silent reuse.

## Conformance levels

| Level | Evidence required | What it does not establish |
| --- | --- | --- |
| Editorial parity | Same manifest/VC set, complete mapping, current generated files and source review | Runtime behavior or a working Surface compiler |
| Core fixture conformance | Actual public checker/interpreter/export/native outcomes for declared cases | Every program, scheduler, platform or driver |
| Surface connector conformance | Real Surface source translated into retained Core; independent behavior and rejection checks | Automatic inheritance of every Core theorem |
| Formal/native correspondence | A named theorem or independent native validation covering the exact translation/adapter | Unrelated profiles or full database parity |

The CPU client inventory covers implemented interfaces at the tested revision. The separate Surface scalar harness compares generated Core, Reference and native observations with independent expectations at `-O0` and `-O2`. Keep the revision, target, toolchain and exact passing or failing cases with each claim.

## Editorial and visual rules

Write precise, connected prose. Give each construct its syntax, static conditions, dynamic behavior, outcome/ownership policy, example and implementation boundary. Keep rationale and experiment history outside normative rules. Use terms consistently and link definitions. Avoid promising performance from syntax or model proofs.

Preserve Golden Swing/Yuzu, the self-hosted Bricolage/Source Sans/Source Code typography and both themes. The reader's primary job is finding and reading a rule. Diagrams are explanatory; the GIF is conceptual, not a recorded compiler run. Keep static alternatives, explicit motion controls, keyboard navigation, readable code/tables, print layout and small-screen access. No runtime web framework or remote font is required.
