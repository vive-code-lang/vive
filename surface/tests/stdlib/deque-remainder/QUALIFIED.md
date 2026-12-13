# Checked deque remainder verbs

The [typed client](application.vive) replays these cases with `std.owned_deque`.
See the [deque guide](../deque/README.md) for commands.

## Draft qualification

Six independent [histories](CASES.json) run through the ordinary public
[draft client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/deque-remainder/application.vive). The client is mode-dispatched and keeps one
owned deque per mode: mode 0 fills a full wrapped ring and rotates it in both
directions through Core's head-only path, pins the zero-count and
count-equals-length boundary no-ops, and refuses over-length counts with every
resident read back afterwards; mode 1 exercises swap_remove_front and
swap_remove_back through the wrap with displaced values, an
index-equals-length boundary refusal, out-of-range refusals for both kinds,
and surviving-order readbacks; mode 2 reorders a wrapped ring with
make_contiguous and re-runs it as a no-op on the contiguous ring and after the
residents drain away; mode 3 truncates a suffix with the survivors readable in
order and leaves a beyond-end request unchanged; mode 4 clears and reinserts
into the retained backing; the final history refuses the initial allocation.
The third tuple word is the final live capacity; the fourth is a mode-local
evidence mask.

| Check | Actual exit and scope |
| --- | --- |
| Provider plans | pinned deque_rotate_left/right, deque_make_contiguous, deque_swap_remove_front/back, deque_truncate and deque_clear edges with the retained owner and scalar formals before the client was authored |
| Preparation probe | 0 for both emitted Core modes and six Reference rows; the evidence-mask scope was trimmed to the entry's slot budget with every Sol audit witness retained |
| Corrected focused run | 0, seventeen methods, 44.726 s, including per-shape plans, S_ENTRY refusals, both call modes, Core admission, and per-history allocation attempts |
| Reference | 0, twelve observations (six histories across inline and shared) |
| Native | 0, 18 commands and 36 observations through inline/shared O0, O2, and ASan+UBSan |
| Cleanup | Six native hosts retired, 1277952 allocated bytes |

The frozen fixture is at `27244f8ed`. The tested Source, facade and test files
are recorded at `406528072` and the existing tools were built from `bc6e03264`.
The standalone Source run command exits 2 for this provider-linked application;
the supported path emits Core through the public export command. The reference
subprocess raises a bounded soft stack limit that handles an infinite inherited
hard limit; the compiled Core admission and native runs are unaffected. The
clear Err arm is unreachable for this checked word binding: the Core drain
refuses only on vacant or out-of-bounds cells, truncate-to-zero visits exactly
the occupied suffix, and nothing allocates. Clear's history starts from a
zero head, so the nonzero-head reset is statically confirmed rather than
executed; the make_contiguous branch coverage is likewise bounded to the
low-less-or-equal-free path and its no-ops. An independent blind derivation
matched the pre-rework rows tuple for tuple; the reworked rotation and
swap-remove rows were re-derived by hand and verified by the Reference
interpreter. These finite tests do not broaden provider authority or establish
database parity.
