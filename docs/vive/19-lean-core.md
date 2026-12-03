# Lean proof checkpoint and merge handoff

> **Historical checkpoint from October 2026.** For current models and commands, start with the [Lean proof guide](../../proofs/lean/README.md).
> The theorem counts, build instructions and merge handoff below refer to the [proof source at `5cb5b145`](https://github.com/vive-code-lang/vive/tree/5cb5b145579bd51a3f041fb5f5861d73f84b5f94/proofs/lean) and its [recorded axiom audit](https://github.com/vive-code-lang/vive/blob/5cb5b145579bd51a3f041fb5f5861d73f84b5f94/docs/vive/results/lean-core.json).

The first formal checkpoint is **kernel-checked with Lean 4.35.0**. Thirteen theorems cover mathematical domain checks and a small idealized Vive core. The full language and current compiler are not proved correct.

## What is checked

| Area | Checked result |
| --- | --- |
| Value domains | Acceptance and rejection exactly match the declared mathematical interval. |
| Checked arithmetic | Accepted add, subtract and multiply results stay inside the interval. |
| Intermediate failures | A later operation cannot erase an earlier rejected addition. |
| Machine translation | A finite binary Turing-machine table compiles to a finite structured core program. |
| Execution | Every finite execution prefix agrees, including control, tape contents and running state. |
| Halting | The compiled core program halts exactly when the modeled machine halts. |
| Nontermination | The compiled program remains running at every observation exactly when the machine does. |
| Turing completeness | Every finite binary Turing machine has a uniform simulation in the idealized core. |

The core has one scalar variable, two booleans, two unbounded bit-list variables, assignments, conditionals, list push/pop/peek and an outer `while` loop. Its translation explicitly expands machine movement into list operations. It has no built-in Turing-machine interpreter or arbitrary transition oracle. Empty tape extensions read as blank. The input machine has a finite transition table.

Execution fuel is an observation parameter: the trace theorem quantifies over **every** natural-number observation length. It does not impose a global execution bound or prove that every program terminates. Turing completeness uses the usual idealization of arbitrarily available storage.

## Proof boundary

`idealized_core_turing_complete` concerns the formal two-stack core. The current numeric-domain frontend has no corresponding unbounded-list implementation, and its fixed-width arithmetic is not this memory model. Do not label that frontend Turing complete from this result.

The domain theorems concern mathematical integers and an option-valued check. They do not establish that Python inference, C emission, Clang, native overflow intrinsics or Wasm implement that model correctly. Parser correctness, full type/effect/resource soundness and the source-to-core/backend simulation remain open. No application parity or new binary-size improvement follows from these proofs.

## Reproduce

```sh
make proof
```

The pinned version is in `proofs/lean/lean-toolchain`. The project uses Lean's standard library, with no Mathlib dependency. `scripts/check_lean.py` builds the model, runs all 13 transitive axiom reports, rejects proof shortcuts and writes the [verification record](https://github.com/vive-code-lang/vive/blob/5cb5b145579bd51a3f041fb5f5861d73f84b5f94/docs/vive/results/lean-core.json).

The current transitive axiom set is **`propext` only**. There are no added proof axioms or incomplete proof placeholders, and no native-decision shortcut. Lean's kernel, its standard logical foundations and the accuracy of the formal statement remain part of the trust boundary. See the official [proof validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) and [axiom reference](https://lean-lang.org/doc/reference/latest/Axioms/).

Proof source lives in `proofs/lean/ViveProofs/`; source, toolchain provenance and the Lake manifest are committed. Toolchains, downloaded archives and `.lake` build output remain ignored. Lean is not linked into the existing native or Wasm kernels.

## Development merge handoff

The systems project has now arrived separately under `core/`. The owner requests leaving that folder untouched until later consolidation. The independent `proofs/lean/` model is not a replacement for that project.

This checkpoint leaves the language frontend, runtime, README and approved Golden Swing identity unchanged. The new code is isolated under `proofs/lean/` and `scripts/check_lean.py`; shared changes add the optional `make proof` target, ignore its build output, and record this checkpoint in the contributor context and progress file.

After merging incoming development:

1. Preserve numeric-domain semantics and existing native/Wasm integration fixtures.
2. Run `make proof` and `./vive verify`; resolve actual semantic conflicts before updating expected results.
3. Build the typed IR/storage implementation needed to express the core's two list variables and structured loop.
4. Prove the source/IR-to-core relationship, then backend refinement. A mathematical core proof does not replace those bridges.
5. Rebuild the local docs and run the link checker when documentation changes.

The next proof work is the implementation bridge and independent validation of the tape model against a separate standard-machine presentation. Neither is silently assumed to be finished by this checkpoint.
