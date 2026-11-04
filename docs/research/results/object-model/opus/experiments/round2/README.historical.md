> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# Round-2 controls (Opus, independently authored, 2026-11-04 UTC)

Small valid programs and intended compiler rejections only. No undefined behaviour, no timing, no re-run of the
invalid E3 lifetime demonstrations. Expected answers were written before compilation (`*/EXPECTED.txt`,
`*/expected_stdout*.txt`). One prediction missed (R4 run 1). It is preserved, and run 2 adds a separately
predeclared variant. Tools (recorded in `r1_footprint/raw/run.log`): rustc 1.87.0 (17067e9ac, LLVM 20.1.1),
rustc 1.98.0 (88d9e12ae, LLVM 22.1.8), clang 18.1.8, gcc 14.2.1, x86-64 Linux. Commands: `run.sh`, `run2_r4.sh`;
summaries: `summary_run1.txt`, `summary_run2_r4.txt`. Compiled outputs are in `build/` (about 48 MiB). They are kept
until the root says reviewers are done, then this directory's `build/` only is removed.

| id | question | result |
|---|---|---|
| R1 `r1_footprint` | which footprint must be frozen for copy and reference transport to be interchangeable? | shallow (copied bytes) mutation: conventions DIFFER; mutation behind a copied handle: same. 4/4 C, 4/4 Rust runs match; Rust rejects shallow mutation during a shared borrow (E0502) and accepts inline `Cell` and `Rc<Cell>` mutation |
| R2 `r2_pin_composition` | which wrappers inherit address sensitivity? | `Box`, `Pin<Box>`, `&` and a record holding `Pin<Box<_>>` are `Unpin`; moving that record leaves the pointee address unchanged; inline containment rejected E0277 (both toolchains) |
| R3 `r3_output_commit` | when may a public result pointer be forwarded to a worker (#205 shape)? | forwarding is equivalent for a worker that writes only on success; it publishes the wrapped prefix (0 instead of sentinel 57005) for a worker that writes and then refuses. 4/4 match. `{ok,value}` carrier returns in `%al`/`%eax` + `%rdx` at -O2 (clang, gcc) |
| R4 `r4_closure_modes` | can ownership use inside a body change type-level acceptance? | yes: let-bound consuming closure is only `FnOnce` (E0525). Run-1 miss: closure written directly as the argument takes kind `Fn` from the expected bound and fails with E0507 instead, so the bound flows backward |
