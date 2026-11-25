# Corrections, version state and proof scope

Read with the [source ledgers](README.md#reading-depth-and-ledger-fields). A mathematical claim, reviewed statement, checked formal development, matching implementation and native behavior are different objects. The ledgers summarize author reports. They are not Vive attestations or independent mathematical endorsements.

## Editorial state is evidence

| Case | Primary-source finding | Vive consequence |
| --- | --- | --- |
| `X008`, `W01`: split abelian eightfolds | [Replacement notice][weil] changes each reversed stabilization trace from `+1` to `-1`. Starting at `I(f1) = -m`, `m` traces leave `-2m`, not zero; the cancellation step cannot be applied. The original split-Weil-class algebraicity argument was withdrawn, not refuted as a mathematical statement. | Make the exact signed premise and its convention part of a replayable obligation. Changing the convention invalidates downstream use even when the name and carrier are unchanged. |
| `X007`, `W02`; `X050`, `W03`: Kuga-Satake correspondences and products of K3 surfaces | The [Kuga-Satake][ks] and [product][k3] notices each rely on an adaptation of the same invalid construction. The claims are left unproved by those papers. Both notices and the Weil notice are dated October 6; [release history][history] lists them together on October 7. | Preserve the original evidence with its state and revoke use under incompatible premises. Map the actual dependency, not every item in the same mathematical family. |
| `X039`, `O655`: taming vs compatibility | The [current revision][taming] still claims a compatible form for the given tamed `J` on a closed connected four-manifold. The cone equality needs `h_J^- = b_2^+ - 1`; a strict-inclusion example rules out treating equality as general. Finding a compatible form does not preserve an arbitrary taming cohomology class. | Track existence, identity and preservation separately; don't replace a stronger failed contract with a weaker one under the same replay key. |
| `X026`, `O718`: incompressible box transport | [Current revision][box] updates the torus projection and common-clock estimates. Positive diagonal determinant-one maps, whole closed rational boxes, effective constructed flows and an all-time guard are material assumptions. This is not a statement about arbitrary flows or robust finite-precision simulation. | Keep the observable-prefix obligation separate from endpoint equality. Match the exact version of the admitted operation. |
| `X058`, `O722`, `O723`: VP/VNP | The [publisher history][history] says the family 379 hierarchy and circuit-bound papers subsume the November 23 preprint; its PDF is unchanged and retained. Arithmetic ranges and field restrictions still matter. The [Anthropic artifact](related.md#proof-production-statement-freeze-and-separate-checking) is a separate development, not a duplicate Lean proof for this source. | Don't double-count a revised result as independent confirmation. Nothing here settles Boolean P vs NP or predicts compiler complexity. |
| October reissues and formalization fixes | Public history separates 14 substantive/citation fixes from 13 propagated reference refreshes, and records later Comparator namespace and configuration fixes. README version links identify the older edition; they do not by themselves prove an unchanged theorem. | Store statement identity and definition closure separately from a version label. Even proof-only fixes must preserve the original receipt and its provenance. |

The [archived manuscripts][archive] remain available. The two ledgers keep the 27 exact earlier-to-current edit relationships, plus the withdrawn-original-to-notice and superseded-to-replacement relationships, rather than folding them into new results.

## Formalization is a separate axis

The pinned [`formalization.yaml`][form] labels its scope `Partial progress.` It has 186 source entries, 184 exact path matches to indexed manuscripts, and 225 `main_results` records naming 199 distinct Comparator configurations. These are separate denominators, not a new coverage percentage. The [repository README][upstream] reports roughly 42% of top-line results and [history][history] records `300 / 719` as an October snapshot. The 248 Markdown scopes include family and companion relationships. A family-level link is weaker than a source path match; an exact source match still does not prove that every claim in the paper is covered. Neither independent-kernel replay nor informal-to-formal equivalence was run here.

The two exact source entries outside the current index are the earlier
taming edition (`X039`) and the superseded VP/VNP paper (`X058`). Do not
transfer that exact match to a revised text through a family link.

| Ledger key | Compare before borrowing |
| --- | --- |
| `O207`, `L103`: log-space derandomization | The [scope][logspace] describes language-class equality in a fixed Turing-machine model with polynomial randomized running time and specified error behavior. That is not proof of every quantitative compiler or resource bound in prose or of a related implementation. |
| `L197`: direct finiteness | The [scope][kaplansky] includes a finitely presented group with an element of odd prime order. It is not the same as the torsion-free manuscript's headline; further nonsoficity also sits outside the stated formalization. Do not use topic or family identity as evidence of theorem correspondence. |
| `O720`, `L378`: ETH | For fixed `k`, the [scope][eth] reports exact counting on canonical `k`-CNF in polynomial space with exponent `O_k(n (log log n)^2 / sqrt(log n))` and a polynomial encoding-length factor. The manuscript separately claims one fewer `log log n` factor in general and `O(n / sqrt(log n))` in the exponent at fixed linear density, with its own polynomial factor. Both are subexponential; neither implies `2^O(n^(1-delta))` for fixed positive `delta`. The conditional lower bound in `O254` uses **positive-rate ETH**; do not extrapolate that historical premise after the later claim. The `O725` lower bound assumes a different **variable-count Weak ETH**. |
| `O721`-`O727`, `L379`: tensor geometry, arithmetic models and combinatorics | The [family scope][tensor] names formal separation and circuit statements and explicitly bounds its claims: it is not identical to every stronger explicit exponent in the papers. Field assumptions (notably the permanent outside characteristic two) and computation models matter. Algebraic gate prices, bit costs and real hardware movement must be reported separately. |
| `O725`, `L109`, `L379`: integer multiplication on tapes | One indexed November paper in family 379; the [earlier family 109 scope][tape] also links it. The paper's worst-case **upper** bound is for one deterministic multitape machine writing the exact full product, with linear visited cells. The logarithmic **lower** bound assumes Weak ETH, including for low bits. An exponent infimum is not an achieved matching constant or a CPU timing bound. |
| `O728`, `O729`, `L380`: linear programming | The [scope][lp] uses rational RAM programs and exact feasible-point, primal/dual, infeasibility and ray witnesses. The prose describes an arbitrary-real scalar-operation result and separately rational bit lengths. Long graph paths on rational polytopes do not lower-bound every LP algorithm. Borrow exact small witnesses, not an LP dependency or the arbitrary-real claim. |
| `G01`-`G06`: November Cogentic releases | The [pinned release READMEs][google] describe completed Mathlib-only formalizations to be released as companions. We reviewed the ten PDFs and the [system paper][cogentic]; did not obtain or replay those six formalizations here. The system paper's expert-verification report describes its own cohort, not an independent confirmation of the later release. |

### A minimal Vive reuse rule

Freeze independently authored source, target/profile, obligation and reachable positive/refusal controls. Record the exact checker statement, resolved definitions and axiom policy, and state which observations are outside the model (such as a native renderer, host adapter, timing or physical I/O). Changes invalidate optional reuse only when checked dependency coverage justifies that decision; uncertainty falls back to fresh evidence. A blocked or unsupported result is not a refutation, and a historical proof is not silently migrated to new semantics. See [the receipt experiment](proposals.md#5-evidence-reuse-keyed-on-what-a-decision-actually-depended-on).

[history]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/history.md
[upstream]: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6
[archive]: https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints
[form]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml
[weil]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Algebraicity-of-Weil-classes-on-split-abelian-eightfolds-September-18-2026/paper.pdf
[ks]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Algebraicity-of-Kuga-Satake-Correspondences-for-K3-Surfaces-October-3-2026/manuscript.pdf
[k3]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-rational-Hodge-conjecture-for-products-of-K3-surfaces-October-4-2026/hodge-conjecture-products-k3.pdf
[taming]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Taming-implies-compatibility-on-four-manifolds-October-6-2026/paper.pdf
[box]: https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Incompressible-Box-Transport-and-Finite-Computation-October-6-2026/manuscript.pdf
[logspace]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/103.md
[kaplansky]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/197.md
[eth]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/378.md
[tensor]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/379.md
[tape]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/109.md
[lp]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/380.md
[google]: https://github.com/google-research/google-research/tree/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers
[cogentic]: https://arxiv.org/abs/2609.40324
