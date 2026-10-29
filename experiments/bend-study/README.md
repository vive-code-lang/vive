# Pinned Bend 2 probes

These independently authored programs exercise checker refusal, erased proofs,
unreachable definitions, affine discard and the documented unbalanced-Array
runtime limit. They import the original compiler modules under Node 24.21.0,
without an installer, package install or network lookup. They do **not** execute
the official Bun CLI proof gate or the Lean 4.34.0 `--verdict` kernel.

Use an ignored clean checkout at
`9d514f3bb0d77524fcaa652645c902e4524eb838`, Node with TypeScript stripping, Clang 18,
GNU `size` and `readelf`. Commit the receiver before its source-pinned run.

```sh
.venv/bin/python experiments/bend-study/check.py \
  --checkout .research-cache/bend \
  --artifacts .local/bend-study/reproduction
```

The C profiles are an upstream-style O3 build and a separately labeled Oz/section
GC/stripped build. Only the first copies the CPU compiler flags inspected in
`bend2/main.ts`; neither substitutes for the supported Bun CLI. Runtime calls use
one CPU worker with the GPU disabled. The C output-only control prints the same
constant; it lacks Bend's general runtime capabilities and is not a language or
application-parity comparison. Single phase durations are diagnostic observations,
not comparative performance measurements. Dynamic libraries, compiler runtimes,
GPU source/artifacts and installation size need separate complete-bundle accounting.

Generated C, JS, executables and full artifacts stay ignored. Raw normalized
receipts belong in `docs/research/results/`; source analysis and the proposed Vive
experiments belong in `docs/research/bend-2-source-study.md`.
