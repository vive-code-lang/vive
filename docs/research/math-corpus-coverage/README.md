# Math corpus coverage and Vive design experiments

Snapshot: November 25, 2026. This expands the [initial Vive research review](../ai-assisted-verification.md) from selected sources to an item-by-item reading record. The most useful changes are **better evidence for existing semantics**, not a new mathematical runtime. Start with a read-only Core report that preserves facts tied to a particular predecessor and descriptor, and a read-only Surface query that explains which argument supplied an outgoing owner. Test an optional `from` assertion only if the query exposes an actual repair gap.

- [Surface and Core experiments](proposals.md): six candidates, rule IDs, counterexamples, controls and promotion gates.
- [Implemented pilots](experiments.md): frontier, owner origin, refusal expansion, scatter publication, decision receipts, explicit wide arithmetic, lookup refresh, selected loop motion, signed predicate validation, and scalar return drafts.
- [Corrections and formalization limits](evidence.md): source states that must survive any reuse.
- [Related AI, verification and compiler work](related.md): the primary-source reading record for the earlier review's lab bibliography plus relevant follow-ups.
- [Indexed manuscripts](manuscripts.tsv) and [companion resources](artifacts.tsv): searchable UTF-8 tab-separated ledgers, with one note and limitation per source.
- [Surface and Core follow-ups](../../surface-core-plan.md#research-follow-ups-after-the-bounded-pilots): concrete studies and rejection gates drawn from additional primary sources.

## What was read

| Source group | Records | What the count means |
| --- | ---: | --- |
| OpenAI indexed manuscripts | 730 | Distinct PDF links in the pinned catalogue, across 375 occupied family IDs. |
| OpenAI previous, superseded and withdrawal PDFs | 31 | 27 previous editions, one superseded preprint and three replacement notices. |
| OpenAI PDF figures and build companions | 27 | Nested preprint artifacts, not additional mathematical claims. |
| OpenAI abridged reasoning summaries | 10 | Reasoning records, not ten independent proofs. |
| OpenAI Lean scope notes | 248 | Per-family descriptions of stated Lean coverage. |
| OpenAI overview | 1 | The overview groups results by topic; it does not rank them. |
| Google Cogentic releases and system paper | 11 | All six November 25 PDFs, all four earlier PDFs on the same pinned page, and the system paper. |
| OpenAI originals later withdrawn | 3 | Archived proof manuscripts at the linked earlier revision, separate from their replacement notices. |
| **Total in the two source ledgers** | **1,061** | Does not include the separate related-work reading record or the 761 editorial READMEs used to assign version state. |

The OpenAI source is [`openai/math@3344da59991ed94f9ba711217b29c1d760badfa6`][openai]; its `CONTENTS.md` SHA-256 is `568e79e5c9d7bd33dc8ab33d3ad841de84109735d8fdcc9a41f29459705f3410`. The Google PDFs and release list are pinned to [`google-research/google-research@ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690`][google]. The Cogentic paper is [arXiv:2609.40324][cogentic]; the ledger records the exact PDF digest. The three archived proof manuscripts come from [the publisher-linked earlier revision][archive]. This is a bounded inventory of the identified releases and relevant related work, not every paper published by an AI lab.

### Reading depth and ledger fields

- **Manuscripts and reasoning summaries:** sampled the actual PDF's opening and applicable theorem/statement excerpts, not just index entries. DeepSeek drafted individual notes from primary excerpts, using catalogue text as secondary context. The focused transfer and editorial cases were cross-checked against their primary sources. This is a scan of every item, not a line-by-line proof audit. PDF page locators, where supplied, refer to the PDF file's pages starting at 1, not its printed numbering.
- **Lean scope notes:** read the prose on matched and omitted claims; do not treat a scope description as a locally replayed proof. `exact-source`, `family-note`, and `unlisted` denote catalogue association, not theorem validity. The manuscript ledger distinguishes all three.
- **Figures:** recorded what the figure depicts, not a standalone mathematical conclusion. Fifteen sparsely labelled PDF assets were visually inspected; the other companion PDFs were read via extract. The released auxiliary source, numerical records and Lean library are cited for scope, not claimed as code audited or executed.
- **Editorial records:** read all 761 top-level preprint READMEs for version/withdrawal state; cross-checked previous links and public history. `indexed` means present at this pin, not endorsed, independently checked or certain. `current-revision` has a publisher-linked older edition. `withdrawn-notice`, `withdrawn-original` and `superseded` keep claims findable without counting them as active results.
- **Identity:** `sha256` hashes the downloaded source bytes, not the notes. Git blob identities were checked against the pinned OpenAI tree where available. `family` is the publisher's identifier; `id` is a ledger key. `O730` is the indexed CAT(0) manuscript in family `337`; a nested parenthesis in its Markdown path required explicit reconciliation. `G01`-`G06` are the new Google releases; `G07`-`G10` are the earlier release papers; `G11` is the system paper. `L` rows retain the publisher family's number. No third-party Lean, proof scripts or native code were run.

## What to take into Vive

| Priority | Surface/Core experiment | Evidence that could stop it |
| --- | --- | --- |
| 1 | Core read-only frontier report: retain correlations for exact predecessor edges, SSA lengths and actual descriptors. | An independently reachable predecessor is lost, or current interval/difference analysis already covers the useful cases. |
| 1 | Surface read-only origin/refusal query, then optionally test `Refused(owner from request)`. | It selects a same-layout owner from the wrong argument, or merely adds spelling without improving independently graded repairs. |
| 2 | Replace sprawling refusal output with a short, expandable checked cause. Meter complete tasks, including failed retrieval/repair. | It recommends a bad edit, removes a live duty, or loses against full context once retrieval and retries are charged. |
| 2 | Validate one group's observable prefix on failure, not just final bytes. | A duplicate, early, or out-of-order publication passes the frozen observer despite an admitted consumer being able to see it. |
| 3 | Test receipts with positive and negative dependencies, then a separate exact numeric library case. | Adding an eligible shadowing declaration leaves a stale hit, or exact arithmetic accidentally removes an intermediate narrow trap. |

Read the [current Surface](../../../surface/spec/SPEC.md) and [Core](../../../core/spec/SPEC.md) specifications together before touching either. No normative specification, public grammar, ABI, checker default, library, or measured performance changes in this review. Several sources are valuable precisely because their goals do **not** transfer: asymptotic factoring and fixed-characteristic logarithms do not justify a crypto change; algebraic circuit bounds do not imply Boolean complexity or compiler-speed bounds; a game solver is not a scheduler. See the [initial review](../ai-assisted-verification.md#google-research-the-november-25-papers) for the exact Google assumptions.

[openai]: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6
[google]: https://github.com/google-research/google-research/tree/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers
[cogentic]: https://arxiv.org/abs/2609.40324
[archive]: https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints
