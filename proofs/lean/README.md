# Vive Lean model

This independent proof project uses pinned Lean 4.35.0 and only its standard library. It is separate from the Core compiler and its own Lean toolchain. Run `make proof` from the repository root with the pinned Lean/Lake toolchain on PATH. The local development cache is also recognized by `scripts/check_lean.py`; toolchains and `.lake` output are not committed.

- `ViveProofs/Domains.lean`: mathematical domain-check acceptance/rejection, checked add/subtract/multiply bounds, and preservation of intermediate failures.
- `ViveProofs/Turing.lean`: a finite binary Turing-machine model; a distinct structured two-stack core; a constructive compiler between them; complete finite-trace simulation; halting/nontermination equivalence; the operational Turing-completeness theorem.
- `AxiomAudit.lean`: transitive axiom reports for all 13 required theorems.
- `toolchain-provenance.json`: the downloaded release and its verified SHA-256.

The current check uses only the standard logical axiom `propext`. No proof holes, added axioms or compiler-trusting native decision procedures are accepted by the checker.

This proves properties of the mathematical models. The current Vive numeric frontend does not accept this stack core. A verified source/typed-IR implementation bridge, full language soundness and backend correctness remain open. The proof toolchain is a development dependency, not a shipped Vive runtime.
