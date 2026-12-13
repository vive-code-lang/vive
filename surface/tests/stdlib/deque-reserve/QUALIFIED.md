# Checked deque capacity reservation

The [typed client](application.vive) replays these cases with `std.owned_deque`.
See the [deque guide](../deque/README.md) for commands.

## Draft qualification

Six independent [histories](CASES.json) run through the ordinary public
[draft client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/deque-reserve/application.vive). The client is mode-dispatched and keeps one
owned deque per mode: mode 0 wraps the four-slot ring and reserves two more
seats, forcing a reallocation onto eight slots with every resident readable in
logical order afterwards and a later push landing without another growth;
mode 1 reserves past the wrapped-addition and ceiling guards, which refuse
before any rounding or allocation and return the identical ring; mode 2 lands
reserve_exact on a seven-slot target that plain rounding would miss; mode 3
reserves when the backing already fits and allocates nothing; mode 4 walks the
exact-request edges (zero additional at a full ring, then a wrapped required
count below the live length); the final history refuses the initial
allocation. The evidence mask in each tuple is mode-local.

| Check | Actual exit and scope |
| --- | --- |
| Provider plans | pinned deque_reserve and deque_reserve_exact singleton Done(0)/Refused(0) edges with retained scalars before the client was authored |
| Preparation probe | 0 for both emitted Core modes and six Reference rows; one authoring slot-budget trim is recorded in the freeze commit |
| Corrected focused run | 0, fifteen methods, 14.663 s, including both plans with retained scalars, S_ENTRY refusals, both call modes, Core admission, and per-history allocation attempts |
| Reference | 0, twelve observations (six histories across inline and shared) |
| Native | 0, 18 commands and 36 observations through inline/shared O0, O2, and ASan+UBSan |
| Cleanup | Six native hosts retired, 1191936 allocated bytes |

The frozen fixture is at `4bf41b8db`. The tested Source, facade and test files
are recorded at `e828dff43` and the existing tools were built from `bc6e03264`.
The standalone Source run command exits 2 for this provider-linked application;
the supported path emits Core through the public export command. The reference
subprocess raises a bounded soft stack limit that handles an infinite inherited
hard limit; the compiled Core admission and native runs are unaffected. An
independent blind derivation matched every tuple and attempt count. Preservation
observations are bounded: the growth history checks every resident after the
low-run move, while the refusal history checks endpoints, length and capacity;
Core inspection covers the remaining residents. These finite tests do not
broaden provider authority or establish database parity.
