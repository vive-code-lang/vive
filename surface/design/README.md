# Surface design guides

Start here to trace a language rule from an example through the frontend
to checked Core. The [Surface specification](../spec/SPEC.md) defines the
supported forms. The [Surface plan](../PLAN.md) tracks open work.

## How does the compiler choose a type?

- For a brace function with omitted contracts, follow the constraints from
  annotations and uses through the solver. Inspect the proof for a single
  resolved body or an entire selected entry. [Inference and proof coverage](inference-proof.md)
- To use a helper with several nominal domains, follow the request for a
  concrete instance. See how a declared Boolean or numeric parameter keeps
  its own type beside the binder. [Private numeric helpers](private-domain-generics.md) · [Fixed scalar parameters](private-template-auxiliaries.md)
- For a library, choose the guide for the form your client loads.
  [Importing a public numeric scheme from source](public-numeric-schemes.md) · [Reading a definition from a package archive](package-numeric-schemes.md)

## What happens when a match selects an arm?

Use [a returned match](returned-match.md) when the arm finishes the function.
To continue with a selected value, see [a scalar binding](scalar-match-values.md)
or [a record binding](record-match-values.md). If the compiler cannot choose a
domain, check [how an arm supplies the result type](match-result-inference.md).

For a copyable result beside a live owner, each path reaching the join must
preserve the required cleanup. The original resource-site proposal is
retained with the fixture that cites it. Read the rule for current support
and the qualification for the cases that ran. [Expression rule](../spec/SPEC.md#s-outcome-024) · [Record beside a resource](../tests/resources/record-match-sites/QUALIFIED.md) · [Original proposal](resource-copyable-matches.md)

## Who owns a resource after a call or loop?

| Follow a resource through… | Read |
| --- | --- |
| Record construction, unpacking and cleanup | [Owning records](owned-wrappers.md) |
| A factory that can fail | [Returning an owner on success](owned-result-factories.md) |
| Arguments evaluated before a consuming call | [Nested owning arguments](owning-call-arguments.md) |
| A module boundary | [Public ownership contracts](owning-module-contracts.md) and [forwarding a stored alternative](public-envelope-call-returns.md) |
| One iteration | [Acquisition and cleanup](iteration-local-owners.md), [returning a named outcome](iteration-local-outcomes.md), [transitions within one family](iteration-local-transitions.md), and [changing resource phases](private-phase-loops.md) |
| A map traversal | [Borrowing or taking a key and value](pair-yield-transport.md) |
| A concurrent task scope | [Launching and awaiting a child](bounded-scoped-pair.md) |

## Where did the syntax budget come from?

The production study counts complete files against a pinned Core baseline.
Its handwritten sketches explore alternative spellings. For the supported
grammar, use the specification. [Token study and method](token-syntax/README.md) · [Counted sketches](token-syntax/sketches.md) · [Surface grammar](../spec/SPEC.md#source-text-and-grammar)

When the implementation changes, update the guide that explains the
affected operation alongside its rule. Keep the original test inputs and
dated results at their recorded revisions. [Documentation standards](../../docs/documentation.md) · [Specification workflow](../../docs/spec/README.md)
