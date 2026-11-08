# Current-parser custody installation candidate

This bounded migration follows the [Surface plan](../../../../../PLAN.md).
The fixed source map, independent recipe controls, real read-only metadata and
one data encoding now pass. [SAVED.md](SAVED.md) identifies the producing
revisions and restored evidence. Captured compiler/worker execution and public
custody remain separate, unfinished gates.

The [policy source](profile_data.py) changes exactly two fixed-width literals
from the historical policy: compiler revision to
`ba0f27482f8a913a232a682c556bafc95e1cc716`, and parser blob to
`233854f3bfb2dbf6e8bafd6d1f3b404e8c5400dc`. The policy remains 4,889 bytes,
blob `d263b3788a793b035bb6d30f0d999b8953c81939`.

Root independently reread all 43 old approved sources and 39 selected compiler
objects. Thirty-eight compiler members are identical; only the parser changes,
from 22,295 to 22,712 bytes. The proposed complete 43-member source total is
493,674 bytes. The worker, snapshot helper, historical `091` query helper,
bootstrap and selected query/owner remain unchanged. Their complete external map
is separately selected at `3137b7300f52f69458f502fbaa36168aa303bb16`.
Do not substitute the checkout's newer query helper or current Core tools.

The [manual seal](MANUAL-FREEZE.json) precedes compiler feedback:

- [Thirteen syntax cases](DIAGNOSTICS.json): four retained literals and nine
  source-derived additions, with exact messages and positions.
- [Five informed valid counterparts](VALID.json): Reader/Result and ordinary
  `core` function/local names. They are unrun, not newly qualified.
- [Eight adjacent budget cases](BUDGETS.json): block, expression, literal and
  source-size boundaries, preserving the existing limits.

The [path-binding addendum](PATH-BINDING-ADDENDUM.json) is essential: the proposed
diagnostic labels describe direct-parser inputs. Actual worker roots, Graph
labels, requests, loaded sets, identities and complete replies remain unselected.
Freeze those associations before worker feedback; never normalize a reply to
match a proposed basename. The Graph and direct-lexer oversized-source messages
are intentionally distinct. The malformed Bool match is no positive typed case.

Next: freeze actual paths/labels and complete replies for the small Source/bridge
gates before execution. Preserve all old captures and their original evidence.
The public consumer/editor connector follows those gates. Neither language
grammar, Core ABI nor either specification changes in this checkpoint; no
equivalence, native or whole-agent cost result is established.
