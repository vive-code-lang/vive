# Consuming-variant authoring controls

Can a writer return a score directly from each flush outcome and still clean
up the right resource? In the November 2026 study, the fused Surface client
and the corrected handwritten Core client agreed on ten histories. The Surface
client used 865 tokens to Core's 1,055 with `cl100k_base`. The original Core
client passed the first nine histories, then failed the tenth.
[Writer contract and fixtures](../../tests/resources/buffered-writer/uncertainty/README.md) ·
[Study record](../../../docs/research/results/consuming-variant-authoring-controls.json)

## Chronology and finite behavior

The [original Surface client](../../tests/resources/buffered-writer/uncertainty/source.vive)
constructs a private `Report` and encodes its 15 alternatives as one word.
The [fused client](fused-source.vive) matches each outcome immediately and
computes the word from the tag and error codes. It keeps the ownership
declarations and numeric refinements. It gives up the named intermediate
payload and the demonstration of storing it before matching.

The independent Core author worked from the provider, contracts and literal
expectations. The [first Core control](core-original.vive) failed admission
with an absolute import. A relative import passed all 19 procedure checks.
The six original cases and three later cleanup cases then passed in the Core
reference interpreter and with GCC 14.2.1 at `-O0` and `-O2` (41 commands).

Reviewing the 15 policies exposed a gap. Suppose the flush returns `Cleaned`
and the adapter injects error 7 after closing the descriptor. The expected
report is `Close(7)`. Its tag is 8 and its first code is 7, so the score is
`8 × 262144 + 7 × 4096 = 2125824`. The first Core control put 7 in the second
code position and returned `2097600` in the interpreter and both native builds.
The file bytes, events and consumption all matched. Only the score exposed
the defect. The [tenth expectation](close-error-counterexample.json) was
written after the review and before executing this case.

The first fix tried to write to a parameter backed by a literal and failed
before native execution. The [corrected control](core-corrected.vive) carries
the code in a local variable. The fused Surface client exceeded the generated
slot budget in inline mode (`S_LIMIT`, exit 2). Shared mode used a development
wrapper that validated a read-only declaration snapshot before lowering.
The producing tools' build revision is unknown.

The final run recorded 115 zero exits. Each corrected client passed the same
ten reference and twenty native observations, covering ten histories across
the two optimization levels. The reference checked the public status and
score. The synchronous native adapter also checked file contents, write
requests, events and which owner was consumed. For example, a `NoReceipt`
payload with code 64 released the selected `Uncertain` owner once and preserved
the caller's output sentinel (`987654321`). Coverage of all 15 policies, OS
failure behavior and asynchronous cancellation remains open.

## Authored counts and tradeoff

The count includes each complete UTF-8 file, including imports, comments and
formatting. Moving the two Core files into the repository shortened their
provider imports. They each passed the 19-procedure check after the move.
The runtime observations above used the earlier paths. Each pair below gives
`cl100k_base` / `o200k_base` tokens with tiktoken 0.12.0. [Count record](counts.json)

| File | Runtime study | After relocation |
| --- | ---: | ---: |
| Surface with named `Report` | 1,226 / 1,229 | 1,226 / 1,229 |
| Fused Surface, shared calls | 865 / 866 | 865 / 866 |
| First Core, nine histories only | 1,043 / 1,047 | 1,031 / 1,037 |
| Corrected Core | 1,067 / 1,071 | 1,055 / 1,061 |
| Provider shared by both clients | 847 / 850 | 847 / 850 |

The original Surface client is longer than either Core client. Fusing the
encoder saves source text, but the result still exceeds half the corrected
Core count. The provider and test infrastructure are common to both clients.
Complete edit, retrieval and repair costs remain unmeasured.
[Token targets](../../TOKENS.md) ·
[Follow-up with shared retry and discard policies](../public-owning-contracts/FINDINGS.md)

## Retained raw evidence and replay limits

To inspect the saved observations, start in the repository root with Python 3,
Git history containing the study revisions and `gh` authenticated for the
Vive release. [Artifact restoration](../../../docs/artifacts/README.md)

```sh
python3 scripts/artifacts.py restore consuming-variant-authoring-controls --from release
study=.research-cache/evidence/pattern-in-scope/consuming-variant-authoring-controls-20261116
python3 -O "$study/review_saved.py" "$study" .
```

The reader prints `passed-offline-authored-control-inspection` after checking
the saved commands, failures, literal expectations and Git inputs. It reads
the final `strong-runtime-development-r2/report.json` and `actual.exit` from
`study-raw.tar.gz`. The release also preserves both failed attempts, the
original nine-case run and the separate post-intake comparison. This is an
offline inspection of the historical run.
