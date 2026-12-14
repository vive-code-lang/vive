# Maintaining the Vive specifications

Look up a source construct in **Surface S0**. Follow its `VC-` identifier into **Core C0** to see what the checker requires and what a caller can observe. For example, `VC-005` connects a borrowed result in a signature to the place that must stay live in the caller. Both references describe the same edition. [Surface VC-005](../../surface/spec/SPEC.md#vc-005) · [Core VC-005](../../core/spec/SPEC.md#vc-005)

| Question | Where to look |
| --- | --- |
| How do I spell a declaration or handle a refusal? | [Surface language rules](../../surface/spec/SPEC.md) and the [Surface quick start](../../surface/README.md) |
| Which values, loans and grants must be available on each path? | [Core language rules](../../core/spec/SPEC.md) and the [Core tools](../../core/README.md) |
| How do I update a draft 491 program? | [Source migration guide](../migration.md) |
| Will this program or library work on my target? | [CPU interfaces and release checks](CPU.md) and [edition changes](CHANGES.md) |
| What has a proof, and under which assumptions? | [Per-entry proof coverage](../../core/design/checked-declarations.md#check-proof-coverage) and the [Lean specification](../../proofs/lean/README.md) |

Open the [Surface reader](../../surface/spec/SPEC.html) or [Core reader](../../core/spec/SPEC.html) from disk to search by chapter, term or rule ID. The paired readers include local fonts, diagrams, keyboard navigation and a print layout. The [local documentation site](../README.md) serves the same editions at `/surface/spec/SPEC.html` and `/core/spec/SPEC.html`.

## Choose the change path

| What changed? | Edit | Verify |
| --- | --- | --- |
| Wording, organization or links | Edit the owning Markdown section. Preserve the public anchors and the rule's meaning. | [Regenerate and check the readers](#normal-commands). Run a worked example if you edit its commands or expected output. |
| Syntax, admission, outcomes, API, ABI or target support | Follow the [paired change procedure](#a-change-to-either-language). | Run the affected compiler or host client, the full spec check and any relevant [release checks](CPU.md#release-checks). |
| An interface source file in the review inventory | Inspect the change relative to the recorded commit. | [Record the source review](#source-review-and-revisions) when it is complete. |
| Reader layout, navigation, diagrams or controls | Edit the shared reader assets or generator. | Rebuild both readers and [test the pages in a browser](#check-the-browser-readers). |

## Files and authority

| Maintained source | What it defines |
| --- | --- |
| [Surface rules](../../surface/spec/SPEC.md), [grammar](../../surface/spec/grammar.ebnf), [Core rules](../../core/spec/SPEC.md) | Syntax, static conditions, observable behavior and boundaries for each profile |
| [Compatibility manifest](compatibility.json) | Paired edition, contract revision, shared rules, profiles, feature mappings and executable clients |
| [Source review](sources.lock.json) | Reviewed commit, inventory of interface paths and reason for the review |
| [Feature catalog](../../surface/features.json), [resource catalog](../../surface/RESOURCES.md) | Surface coverage and links to individual studies |
| [Changes](CHANGES.md) | Compatibility impact and migration advice for each edition or contract revision |
| [Reader generator](../../scripts/specs.py), [shared assets](../../assets/spec/), [grammar probe](../../scripts/spec_grammar.py) | HTML rendering, checks and example recognition |

Edit the prose outside the marked generated blocks in `SPEC.md`. For a generated table, change its catalog or manifest. For a grammar production, edit `grammar.ebnf`. Regeneration replaces the marked blocks and both `SPEC.html` files. Include those outputs with their sources in the same commit.

## Normal commands

From the repository root, run `make setup` once to install the pinned documentation dependencies. After an editorial change, regenerate the pair. This command checks both readers before writing and leaves unchanged files alone.

```sh
make specs
```

To check a checkout without writing files, run `make spec-check`. It verifies generated content, edition and rule IDs, local targets, fragments within the paired HTML, coverage tables and grammar examples. Both commands work offline after setup. Read the generated diff before committing. If the check reports stale HTML, regenerate from the authored sources.

The grammar probe reports the file, line and column of an undefined production or a rejected example. For a fenced example, the position is in the Markdown file. Mark each complete Surface example with `<!-- vive:check -->` immediately above its fenced `vive` block. The grammar probe reads it and `python3 scripts/check_doc_examples.py surface/spec/SPEC.md` checks the same text with the compiler.

For draft 491 and earlier research, use the [original manifest](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/docs/spec/compatibility.json) and [verification procedure](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/docs/spec/README.md#normal-commands). Run `make spec-check` in an isolated checkout of `909abda2` to restore the research receipts and check them against the corresponding draft grammar and independent expectations. The current manifest lists the rules and clients for this edition.

### Run executable cases

For a focused replay, install the [Core toolchain](../../core/README.md#try-it) and pass one or more IDs from `fixtures` in the [manifest](compatibility.json). The [Core harness](../../scripts/spec_conformance.py) builds the tools those fixtures use. The first example needs a C compiler and checks that Reference and native execution both return 116. The second checks that Core rejects a byte window used with the wrong view.

<!-- vive:run -->
```sh
python3 scripts/specs.py --fixture packed-word-byte-window packed-word-window-wrong-view
```

```text
packed-word-byte-window passed (positive, native storage)
packed-word-window-wrong-view passed (negative)
```

When a result differs, the harness names the fixture and shows the observed and expected values. A focused replay skips the paired readers, archived evidence and other clients. It leaves any existing conformance report untouched.

The full run compiles Rust callers and runs C probes with AddressSanitizer and UndefinedBehaviorSanitizer. Install `rustc` and a C compiler with both sanitizer runtimes. If the default C compiler lacks them, set `CC` to the path of one that has them. The harness saves `conformance.json` in `VIVE_SPEC_RESULTS`.

If the pinned Lake is outside your `PATH`, pass `--lake /path/to/lake` to `scripts/specs.py`. Nested checks use the selected Lake and Lean while native builds keep the host compiler and linker.

```sh
export VIVE_SPEC_RESULTS=$(mktemp -d)
make spec-conformance
```

For a Surface change, run the [affected Surface tests](../../surface/TESTING.md) through `./dev check surface` or a focused client. For CPU releases, the [target harness](CPU.md#release-checks) records the individual client outcomes. Use the [storage replay](../../core/spec/storage/README.md) or [foreign-provider harness](../../core/bench/foreign/check.py) when the rule depends on those adapters.

### Check the browser readers

Run this check in a Git checkout because the browser report records the current revision. Start `./vive docs --port 8787` from the repository root. In a second shell with Node, Playwright and Chromium available, run the browser matrix against the running site. Keep the site in place until the check exits.

```sh
export VIVE_SPEC_RESULTS=$(mktemp -d)
VIVE_DOCS_URL=http://127.0.0.1:8787 node scripts/spec_browser_check.cjs
```

The [browser harness](../../scripts/spec_browser_check.cjs) also opens the committed readers from disk. Inspect its report and screenshots for both themes and the desktop, tablet and mobile layouts. `PLAYWRIGHT_MODULE` and `CHROMIUM_PATH` select local installations.

## A change to either language

1. Find the shared `VC-` rule in both layers. Identify the relevant layer rule, feature or resource profile. Agree on ownership before changing a shared interface.
2. Describe what the caller supplies and observes on success, refusal and fault. Identify any change to ownership, lifetime, effects, visibility, native transport or target support. Give a representative accepted program and the rejection case that distinguishes the rule.
3. Update the implementation, independent fixtures and the affected text together. Where code and prose disagree, resolve the intended behavior and capture the discrepancy in a regression case. Mark proposed connectors as candidates and spell out the admission obligation for Core.
4. Update the manifest and [change record](CHANGES.md). Record the compatibility conclusion for the companion layer. Retain stable `VC-`, `SF-` and `RP-` IDs and the worked SSH example. Give a superseded rule a disposition and a link to its successor.
5. Review affected interface source, regenerate both readers, then run the checks for the changed behavior. Report the revision, environment, cases, observations and remaining limits in the [publication handoff](../agent-coordination.md).

## Source review and revisions

The **edition** names the paired reference. Advance the **contract revision** when a shared observable contract changes. An editorial correction can retain both numbers.

Under the [1.x policy](CPU.md#compatibility-policy), earlier valid source must keep working unchanged in every minor and patch release. A breaking change needs a new major version, a new paired edition and migration instructions.

The [review record](sources.lock.json) names a Git commit and the repository-relative `paths` in scope. A path ending in `/` covers all tracked files below that directory at that commit. Use `git ls-tree -r --name-only COMMIT -- DIRECTORY` to list them and `git show COMMIT:PATH` to read a file. Untracked build products, working edits and later commits leave the recorded scope unchanged.

Commit the implementation first. Inspect `git diff COMMIT HEAD -- PATH` for each affected entry. Review additions, moves and removals too. When you refresh the record, a directory will include any files committed under it at the new revision. Update entries for individual files or directories that moved and for new interfaces outside the listed directories.

Record the reason for the review, then regenerate the references. This example assumes you reviewed export admission.

```sh
.venv/bin/python scripts/specs.py --refresh-lock --reason "Reviewed VC-013 export admission and both outcome fixtures"
make specs
```

The refresh records `HEAD` in the lock, manifest, Surface checkpoint and change record.

## Conformance levels

| Claim | Evidence to cite |
| --- | --- |
| The paired texts agree | Edition, shared IDs, mappings, generated-reader check and recorded source review |
| Core admits, rejects or executes this case | Public checker, interpreter, export or native client with an independent expected outcome |
| Surface lowers this program correctly | Actual Surface source, retained Core and observed Reference or native behavior, including the applicable rejection cases |
| A property holds for a modeled program | Named theorem, premises, modeled operations and the translation or adapter covered |
| A native target passed the release cases | Target, compiler and package revisions, client identities, exit codes and observations |

## Editorial and visual rules

Follow the [documentation standard](../documentation.md). Put a construct's syntax, requirements and observable behavior together. Link to a runnable example and identify which profile implements it. Keep dated qualification in the owning study so readers can find the rule without reconstructing its history. The [editorial research](RESEARCH.md) records the references used to design this workflow.

Use the [shared visual identity](../design/DESIGN.md) and self-hosted typography. Give animated diagrams a static alternative and explicit motion controls. Check that keyboard users can reach the rule and that code and tables scroll within the available width.
