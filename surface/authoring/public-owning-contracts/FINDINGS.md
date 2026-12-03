# Sharing retry and discard policies in a writer

Both Surface and handwritten Core can share a writer implementation across
two clients. After a partial write, one client retries the known unwritten
suffix and the other discards it. The November 2026 comparison gave each
language a shared policy and two wrappers that pass a literal retry flag.
Both produced the expected outcomes. Removing comment-only lines from the
count brought the two implementations within five tokens of each other under
either tokenizer. [Surface recipe](sources.py) ·
[Core library](controls/core-library.vive) · [Results](QUALIFIED.json)

## What executed

The [frozen control packet](FACTORED-CONTROL.md) records the initial admission
checks and independent expectations. At `1a7ae934f`, the [runtime check](check.py)
ran each policy with Surface inline calls, Surface shared calls and handwritten
Core. Of 465 commands, 459 exited zero. Each of the six implementations also
refused a build without the required foreign grant (exit 1). The runner and
supervisor both exited zero.

| Observation | Reference | Native |
| --- | ---: | ---: |
| Reused writer histories | 33 | 66 |
| Discard policy on the original `DirtyLeft(7)` input | 3 | 6 |
| Three cleanup controls | 18 | 36 |
| Four invalid inputs | 24 | 48 |
| Scripted close and discard errors with code 7 | 9 | 18 |

The counts include repeated observations of the same inputs. The reference
interpreter checked the public result and the number of elements held. For
the writer and cleanup histories, the native observer also checked file bytes,
events and ownership. It caught 18 deliberately faulty executions that
returned the expected score while producing incorrect effects. The scripted
terminal errors tested scores only. The four invalid inputs were refused before
resource acquisition.

## Authored text screen

The [counter](tokens.py) at `b1fff1bd4` tokenized each authored file separately
with tiktoken 0.12.0, including comments and formatting. The totals charge each
shared file once and exclude generated code.

| Authored files | `cl100k_base` tokens | `o200k_base` tokens |
| --- | ---: | ---: |
| Surface contract | 328 | 325 |
| Surface shared policy | 712 | 714 |
| Two Surface wrappers | 104 | 108 |
| **Surface total** | **1,144** | **1,147** |
| **Handwritten Core total** | **1,259** | **1,271** |
| Common provider | 847 | 850 |

The Surface/Core ratios are 0.909 and 0.902. Charging the provider to both
sides gives 0.945 and 0.942. Removing comment-only lines from both sides
leaves Surface at 1,144 / 1,147 and Core at 1,141 / 1,152. This last
calculation uses the recorded text without running a separate implementation.
The [study record](../../../docs/research/results/factored-writer-linux-20261116.json)
also gives each client's cost when it must read all dependencies, totals for
repeated uncached reads and the shared adapter and observer costs.

## Consequences for development

Even removing the entire 328-token Surface contract would leave 816 tokens,
above half the 1,259-token Core total. The Surface contract specifies numeric
ranges, which module owns the resource policy and the exact finalizer. Matching
the observed results leaves open whether direct Core enforces these same
static guarantees. The [token target](../../TOKENS.md) also requires measuring
complete tasks, including context retrieval, edits, failed attempts and repairs.

- The [package follow-up](PACKAGE-INTAKE.md) exercised a separate client
  importing the existing writer contract and provider. It also identifies the
  cases where checking stopped before reaching the intended visibility rule.
- The [edit cost study](TRANSACTION-COSTS.md) counted saved CLI requests and
  replies, including two stale applies. It describes which parts of the
  agent's exchange remain unobserved.
- The [scalar binding experiment](../binding-drafts/README.md) counted 130 /
  133 tokens for a template plus mapping, against 103 / 105 for explicit
  Surface declarations. Include the mapping whenever evaluating that approach.

## Inspect the saved run

From the repository root, use Python 3, Git history containing the recorded
revisions and `gh` authenticated for the Vive release.
[Artifact restoration](../../../docs/artifacts/README.md)

```sh
python3 scripts/artifacts.py restore factored-writer-linux-20261116 --from release
study=.research-cache/evidence/pattern-in-scope/factored-writer-linux-20261116
python3 -O "$study/review_saved.py" "$study" .
```

The reader prints `passed-offline-factored-writer-inspection` after checking
the saved runtime and supervisor receipts, selected Git inputs and both
tokenizer rows. For the original runtime command and toolchain details, see
the [retention summary](../../../docs/research/results/factored-writer-linux-20261116.json).
