# Surface recovery state

Continue autonomously on shared `main`; read [HANDOVER](../HANDOVER.md) and local guards.

S-MODULE-017 (D257/C269) admits exact stored outcomes with optional ownership:
empty/scalar-only arms coexist with at most one ordinary finalized resource per
arm. One explicit take, exact mapping and existing closure/finalizer authority
remain required. All-scalar sums stay copyable; potentially owning envelopes
stay linear even when Empty. No new Core operation or native owning ABI.

At `87b71c89c` / tools `67ae26ef9`, the frozen runtime passes 206 expected command
statuses, 112 Reference / 224 native observations, 32 cells and both call modes.
Both Result words, trap sentinels and canaries match. All 64 owned libraries were
closed and retired (1 MiB allocated). Native finalizer/free/OS counts are unobserved.
The separate 20 focused methods pass; full regression status is recorded below.

Next finish the optional-owner checkpoint (#439), then qualify exact private
stored-envelope passthrough through a taking helper. Reuse Delivery and existing
transfer/cleanup; freeze guard failures before and after transfer. Public/native
owning returns, general carrier composition and whole-agent costs stay separate.

Earlier #435/#436/#437 and normal editor #438 retain their original evidence and
pins. The 2x whole-agent minimum remains open; continue pursuing greater gains.

Full regression: 2843 methods pass (exit 0) at `87b71c89c`.
