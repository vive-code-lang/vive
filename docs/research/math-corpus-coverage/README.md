# Math corpus coverage and Vive design experiments

The November 25, 2026 reading record covers 1,061 items from the pinned OpenAI math and Google Cogentic releases. The review asked which methods could help Vive explain a compiler decision or test it independently. Follow a [proposal](proposals.md) to see the motivating question, then use the [pilot guide](experiments.md#replay-a-pilot) to find a fixture, run the check and inspect its scope. The [Surface](../../../surface/spec/SPEC.md) and [Core](../../../core/spec/SPEC.md) references describe the language rules in the current checkout.

## Follow a question from source to experiment

| If you want to… | Start here |
| --- | --- |
| Find the passage that motivated a proposal | Search the [manuscript ledger](manuscripts.tsv) and [companion ledger](artifacts.tsv) by title, publisher family or item ID. Each row includes a source URL, locator, description and limitation. |
| Check the status of an edition or a Lean claim | Read the [correction and formalization notes](evidence.md) alongside the ledger’s `edition` and `formalization` fields. |
| Understand how the mathematical method applies to a compiler | Read the [six proposed experiments](proposals.md). Each names an existing rule, a counterexample and an observation that would rule out the change. The [original review](../ai-assisted-verification.md) and [related work](related.md) describe the sources behind those choices. |
| Replay a result | Use the [pilot selector](experiments.md#replay-a-pilot). For example, the [branch controls](experiments.md#frozen-decision-controls) pair a span with its read index on each incoming edge and check whether all branches have room for four bytes. |
| Find the next decision | Consult the [Surface and Core plan](../../surface-core-plan.md#research-follow-ups-after-the-bounded-pilots) for the remaining questions and their controls. |

For example, from the repository root, find the indexed manuscript `O730` in the tab-separated ledger.

```sh
rg '^O730\t' docs/research/math-corpus-coverage/manuscripts.tsv
```

The row belongs to family `337`. Use its `source_url` and `locator` to read the passage. Check `related_ids` for other editions and `scope_or_limit` before citing the mathematical claim. The `vive_disposition` field records how the reviewers assessed its relevance.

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

The original review prioritized the following questions. Each linked pilot reports what happened when the researchers tried the idea on a small fixture. Use the stopping condition to judge whether the result supports a broader change.

| Original priority | Question and pilot | What would stop the proposed change? |
| --- | --- | --- |
| 1 | Can a [Core report](experiments.md#run-the-reports) preserve the relationship between an incoming edge, the descriptor it selects and the length at that point? | It loses a reachable predecessor, or existing interval and difference analysis already proves the useful cases. |
| 1 | Can a [Surface query](experiments.md#observed-results) identify which argument supplied a returned owner? | It selects an owner from the wrong argument when two owners share a layout. An optional `from` assertion would need evidence that it improves independently graded repairs. |
| 2 | Can a [short refusal diagnostic](experiments.md#expand-a-refusal-diagnosis-without-choosing-a-repair) reveal more context on demand? | It omits a live duty or suggests an incorrect edit. Compare complete repair tasks, including failed retrievals and retries, with giving the agent full context at the start. |
| 2 | Can a [scatter check](experiments.md#observe-publication-around-a-grouped-scatter-refusal) catch an incorrect write before a refusal? | A duplicate, early or out-of-order write visible to a caller passes the observer. |
| 3 | Can a [cached decision](experiments.md#revalidate-a-closed-decision-receipt) track both the declarations present and the ones absent at lookup? | Adding an eligible declaration that shadows the old one yields a stale answer. |
| 3 | When is [wide arithmetic](experiments.md#qualify-explicit-wide-arithmetic-at-the-boundary) useful at a numeric boundary? | A transformation silently removes a narrow trap that the original program could observe. |

The [source review](../ai-assisted-verification.md#google-research-the-november-25-papers) gives the assumptions behind the Google results. Transferring a method requires a separate Vive argument about the relevant semantics and a control that can detect failure. For example, an algebraic circuit bound concerns a specific arithmetic model. A compiler-speed claim would require a workload and measurements on the compiler itself.

[openai]: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6
[google]: https://github.com/google-research/google-research/tree/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers
[cogentic]: https://arxiv.org/abs/2609.40324
[archive]: https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints
