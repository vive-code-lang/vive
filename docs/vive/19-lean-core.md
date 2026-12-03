# First Lean proof checkpoint

The first standalone model used Lean 4.35.0 to check 13 named theorems about numeric domains and a two-stack machine. The archived report lists each theorem and its transitive axioms. Their combined axiom set was `{propext}`. [Audit record](results/lean-core.json) · [Toolchain provenance](results/lean-core-toolchain.json)

The maintained specification imports the Core compiler and uses its pinned Lean version. Run `make proof` to check the specification or `./dev check formal` for the combined suite. The proof guide describes the guarantees and their assumptions. [Current Lean specification](../../proofs/lean/README.md)

## Mathematical domains

A domain is a closed interval of mathematical integers. Its check returns the input exactly when the input lies in the interval. Checked addition, subtraction and multiplication apply that check to their mathematical result. The composition theorem shows that a rejected addition propagates through any subsequent option-valued computation. These statements describe the mathematical operations independently of a machine width or backend. [Domain model](../../proofs/lean/ViveProofs/Domains.lean)

## Two-stack machine

The translation compiles a finite binary Turing-machine table into assignments, conditionals, stack operations and an outer `while` loop. The two stacks hold tape cells to the left and right of the head. Reading beyond either stack gives a blank. One iteration simulates one transition.

`run_correct` quantifies over every initial state and every finite observation length. After that many transitions the translated store encodes the same control state, tape contents and running flag. This gives equivalence of both halting and divergence. The resulting `idealized_core_turing_complete` theorem applies to the two-stack interpreter with unbounded storage. [Machine model and simulation](../../proofs/lean/ViveProofs/Turing.lean)

## Reproduce the historical audit

The audit record gives `b401691e777d188fecba9a6071633e2fc7c6bdf8` as its Git base. The standalone project at that revision contains the 4.35.0 pin, both models and the original 13-declaration audit. In a checkout of that revision with its pinned toolchain, run the following commands.

```sh
cd proofs/lean
lake build
lake env lean AxiomAudit.lean
```
