# Vive recovery checkpoint

Continue autonomously; no owner pause. Root owns HEAD/index; helpers use /tmp.
Read AGENTS.md and .local/LOCAL_AGENTS.md for active guards. Never publish credentials.

Private exact stored-envelope return (#440, S-MODULE-018) is implemented at
`f3ba2aeab`, with all five tools built there (exit 0) and 23 focused methods passing.
At `df50ab3a5` / tools `f3ba2aeab`, all 26 runtime commands pass: 36 Reference /
72 native observations across four cells, both call modes and O0/O2. The frozen
nine contexts distinguish helper-before-return and caller-after-return guard traps.
Both Result words, raw sentinels and canaries match; eight owned libraries were
closed and retired (131,072 allocated bytes). No exact native finalizer/free,
helper-entry or OS observer exists in this gate.

The helper explicitly takes and returns the exact mapped private envelope by its
original formal name after scalar work. Existing custody and lowering transfer
it intact. Public returns, constructors, direct returned calls, aliases and inferred
results remain excluded. Paired D258/C270 records this bounded profile. Immutable baseline/build/focused/runtime evidence is verified and catalogued.

Next publish #440, then inspect direct returned helper calls as a bounded reuse
improvement. Keep expected behavior independent; reuse Delivery/provider rather
than inventing a new carrier. Preserve public/finalizer authority and native S_ENTRY.

Earlier optional-owner S-MODULE-017 (#439) is pushed at `0cf8e8f0f` and closed.
Its 20 focused methods, 112 Reference/224 native observations and separate full
2,843-test pass at `87b71c89c` retain their own pins and verified releases. Do not
relabel that full suite as fresh qualification of #440. See the evidence summaries
under docs/research/results/optional-owning-consumers*.json. Minimum 2x whole-agent
cost, broader resources/concurrency and native/application parity remain open.

Active Core Lean cache (~2.6 GiB) is retained for continuing builds; no owned Rust
outputs. Fable’s second consultation is complete.
