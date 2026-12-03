# Outcome routing: what the next source screen found

**Neither candidate justifies a new language feature on a 2x compression claim.**
An explicit outcome policy removes more repetition than expression matches, but
the complete example still misses the minimum against strong handwritten Core.
Keep both sketches available for later compositional work; do not add their
keywords to the compiler on the strength of these counts.

The [protocol](PROTOCOL.md) was committed at `0724bd63`; candidate fragments,
incremental teaching cards and counting code at `92eb9f31`. The sketches are
unimplemented. Their complete reconstructed sources are in the
[count record](../../../docs/spec/results/surface-outcome-routing-screen.json).
The original sum declarations, acquisition branches, cleanup, guards and shared
provider stay counted. No candidate has passed a parser or behavior test.

## Complete source, not a short excerpt

| Two-owner treatment | cl100k | o200k | Surface/Core including provider |
| --- | ---: | ---: | ---: |
| Qualified inferred Surface | 506 | 497 | 0.862 / 0.852 |
| Proposed expression matches | 471 | 462 | 0.825 / 0.815 |
| Proposed explicit outcome policy | 406 | 397 | 0.758 / 0.747 |
| Strongest qualified handwritten Core | 638 | 638 | — |
| Shared provider, added once to each side | 319 | 315 | — |

The policy saves 100 client tokens: 19.8% / 20.1% against existing Surface, not
Core. Its incremental teaching card costs 146 tokens. This does not predict
an agent’s learning or repair cost; it makes the cold-start burden visible.
Expression-match cards cost 116 / 119 tokens for a 35-token source reduction.

On the separate full three-cause Surface fixture, expression matches change
690 / 687 tokens to 655 / 652; policies to 588 / 585. That file has additional
copy/reset/projection exports. No qualified handwritten Core control is supplied
for that complete file, so it receives no Surface/Core ratio.

With the shared provider unchanged, reaching 2x on the two-owner task would
require a client of at most 159.5 / 161.5 tokens. Punctuation removal alone is
far from that budget. This is an accounting constraint for this visible task,
not a new per-task requirement: [the minimum gate](../../TOKENS.md) remains a
preregistered corpus median with every family and failure reported.

## Where repetition actually occurs

The [exploratory census](../../../docs/spec/results/surface-outcome-site-survey.json)
retains 24 existing fixtures spanning scalar, Result, module, transition and
resource capabilities. It finds 115 match nodes, 65 with only direct-return arms,
and 159 direct-return arms. Selection and a private pilot preceded the public
counter; it is not a prospective holdout. AST shape does not establish whether
an owner-valued match can safely become a value expression. File totals exclude
dependencies/providers and have no efficiency denominator.

This supports looking beyond one forwarding example. It does not justify
adopting every shorthand. Next examine whether closed outcome interfaces let
ordinary reusable libraries remove repeated contracts and policies, with no
new cleanup language. Public copyable outcome inputs are currently excluded;
changing that requires its own independent contract and Core word-boundary
tests. Resource owners, loans and hidden runtime machinery are not implied.

## A changed premise, not a product victory

The earlier product screen correctly found a conditional lower bound of
312 / 522 = 0.598 with eight unchanged 39-token wrappers, even if their shared
policy were free. Static forwarding now uses 16 tokens per client. Repeating
the same *hypothetical* exercise gives 128 / 522 = 0.245. The old result remains
true for its old clients. A zero-cost policy is still imaginary, and this
calculation supplies neither product syntax nor a whole-agent result.

## Design lessons from existing languages

Rust specifies a match as a value-producing construct and distinguishes matching
a value from matching a place. Vive would need its own evaluation-once and
custody rules; importing expression syntax does not import Rust’s borrowing
semantics. [Rust match expressions](https://doc.rust-lang.org/reference/expressions/match-expr.html).

Rust’s compiler checks pattern usefulness to identify unreachable and missing
cases. A bounded Vive policy can check a finite set of named failure roles,
but must reject duplicates and omissions rather than trusting constructor names
or equal payload types. [Rust exhaustiveness checking](https://rustc-dev-guide.rust-lang.org/pat-exhaustive-checking.html).

These are prior-art lessons, not novelty claims. Exact nominal joins, zero-valued
failures, same-typed outer/inner roles, stable legacy tags and explicit operation
order remain necessary. Neither a value product nor a policy chooses cleanup.

To recount the historical inputs, use a clean checkout of
[`92eb9f31`](https://github.com/vive-code-lang/vive/tree/92eb9f316adf7dd64f03563ac5ea1717749bd033) with its
Git history. The counter checks the candidate controls against their execution revisions.
Run from that checkout's root with `surface/authoring/requirements.txt`
installed in `.venv`.

```sh
.venv/bin/python surface/authoring/outcome-routing/survey.py --output /tmp/vive-sites.json
.venv/bin/python surface/authoring/outcome-routing/count.py --output /tmp/vive-routing.json
```

Both counters require committed, unchanged inputs and pin tiktoken 0.12.0.
No native, binary-size, compile-time or whole-agent gain follows from this screen.
