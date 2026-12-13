# Checked deque edit verbs

The [typed client](application.vive) replays these cases with `std.owned_deque`.
See the [deque guide](../deque/README.md) for commands.

## Draft qualification

Seven independent [histories](CASES.json) run through the ordinary public
[draft client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/deque-edits/application.vive). The client is mode-dispatched and keeps one
owned deque per mode: mode 0 swaps ring-wrapped endpoints and refuses an
out-of-range right index with the identical ring; mode 1 removes the logical
middle and the head through the wrap with displaced values and surviving order;
mode 2 fills the ring exactly and refuses a valid-index insert whose growth is
denied, retaining the item and deque; mode 3 accepts end, head and middle
inserts across the wrap; mode 4 composes the three verbs on one wrapped deque;
mode 5 refuses the initial allocation; mode 6 walks the guard edges - refused
out-of-range left, right and equal-but-invalid swaps, the same-index no-op, an
insert past the end on a full deque that refuses through the index guard
before any growth allocation, a removal past the end answered Empty, and a
suffix-branch removal. The third tuple word is the final live capacity; the
fourth is a mode-local evidence mask.

| Check | Actual exit and scope |
| --- | --- |
| Provider plans | pinned deque_swap, deque_remove and deque_insert edges with the retained owner and scalar formals before the client was authored |
| Preparation probe | 0 for both emitted Core modes and seven Reference rows; three authoring corrections are recorded in the freeze commit (slot-budget trim, ring-index relabeling, evidence-mask sum) |
| Corrected focused run | 0, sixteen methods, 37.944 s, including per-shape plans, S_ENTRY refusals, both call modes, Core admission, and per-history allocation attempts |
| Reference | 0, fourteen observations (seven histories across inline and shared) |
| Native | 0, 18 commands and 42 observations through inline/shared O0, O2, and ASan+UBSan |
| Cleanup | Six native hosts retired, 1265664 allocated bytes |

The frozen fixture is at `94b5f9870`. The tested Source, facade and test files
are recorded at `26bc66d0e` and the existing tools were built from `bc6e03264`.
The standalone Source run command exits 2 for this provider-linked application;
the supported path emits Core through the public export command. The reference
subprocess raises a bounded soft stack limit that handles an infinite inherited
hard limit; the compiled Core admission and native runs are unaffected. An
independent blind derivation matched all six original rows, tuple for tuple;
the seventh history's guard order was verified against the Core source by the
Sol audit and its words by the Reference interpreter. Preservation
observations are bounded as recorded: the guard history observes both
residents after every refusal, while the earlier modes observe the residents
their steps touch. These finite tests do not broaden provider authority or
establish database parity.
