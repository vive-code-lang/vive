# Products, accumulation and policy

The candidate mechanism is not new mathematics or a claim of language novelty.
Rust's reference describes structures as heterogeneous products with named
fields and separately specified layout. That supports treating role identity
and physical representation as separate decisions; it does not supply Vive's
desired outcome policy. [Rust structure types](https://doc.rust-lang.org/reference/types/struct.html).

Lean's `Validate` example accumulates errors where `Except` stops on the first
error. The distinction belongs to the chosen combinator. For Vive, a product of
already computed Results must preserve successes as well as failures; an
accumulating validator is not automatically equivalent. Neither construction
implies permission to reorder acquisition or cleanup. [Applicative functors in
Functional Programming in Lean](https://leanprover.github.io/functional_programming_in_lean/functor-applicative-monad/applicative.html).

Python's exception-group design explicitly addresses unrelated failures,
including cleanup masking an earlier error. It preserves grouping and metadata
and treats changing an API to raise groups as a compatibility decision. Vive's
ordinary typed Results and modeled traps have different contracts; borrowing the
motivation does not justify adding exception trees or changing trap outputs.
[PEP 654](https://peps.python.org/pep-0654/).

These are design lessons, not evidence that a product improves Vive. The local
hypothesis is narrower: naming independent outcome roles may remove repeated
subset enumeration. The [screen protocol](PROTOCOL.md) counts the conversion
back to existing tagged results and gives Core the same representation. Existing
resource modules establish lexical/provider correctness, not compression. The
three-cause sum still carries every cause; its declared alternatives and original
tests remain unchanged.

Sources checked 2026-10-27. No compiler or native result is attributed to this
literature review.

A read-only, no-tool Claude Opus 5.5 max-effort consultation completed on the
same date. It challenged construction-only savings: a shared policy is a fixed
cost, while each forwarding wrapper remains. It suggested capturing named
ordinary outcomes at each call site while retaining explicit sum tags and
payload order. That is an unadopted candidate, not implemented syntax or proof.
The screen first checks the fixed-cost ceiling using actual per-file counts.

Two details need stronger treatment than the consultation sketch. Marginal
costs must compare the same source families, rather than fitting across a
flat-to-modular crossover. A successful work value must remain available to an
explicit all-success policy without being silently discarded or captured by
an unspecified binder. Ordinary refusals may accumulate, but a modeled trap
still stops evaluation; arbitrary provider faults gain no continuation promise.
