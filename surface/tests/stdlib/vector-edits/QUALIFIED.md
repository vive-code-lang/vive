# Checked vector edit verbs

Six independent [histories](CASES.json) run through the ordinary public
[Source client](application.vive). The client is mode-dispatched and keeps one
owned vector per mode: mode 0 swaps the first and third residents on an
exact-fit backing and refuses a swap whose first index equals the live length,
leaving identical contents, length and capacity; mode 1 clears and reinserts
into the retained backing; mode 2 truncates a suffix with the survivors
readable in order; mode 3 truncates beyond the initialized prefix and leaves
the vector unchanged; mode 4 swaps boundary indices on a fuller vector and
refuses at the out-of-range boundary; the final history refuses the initial
allocation. The evidence mask in each tuple is mode-local. Vector init records
exactly the requested capacity.

| Check | Actual exit and scope |
| --- | --- |
| Provider plans | pinned vector_swap, vector_clear and vector_truncate singleton Done(0)/Refused(0) edges with retained formals before the client was authored |
| Preparation probe | 0 for both emitted Core modes and six Reference rows; no derivation corrections were needed |
| Corrected focused run | 0, sixteen methods, 12.875 s, including the byte-exact additions mechanism, the three plans with retained formals, S_ENTRY refusals, both call modes, Core admission, and per-history allocation attempts |
| Reference | 0, twelve observations (six histories across inline and shared) |
| Native | 0, 18 commands and 36 observations through inline/shared O0, O2, and ASan+UBSan |
| Cleanup | Six native hosts retired, 892928 allocated bytes |

The frozen fixture is at `5642680e3`. The tested Source, facade and test files
are recorded at `9e38926c9` and the existing tools were built from `bc6e03264`.
The standalone Source run command exits 2 for this provider-linked application;
the supported path emits Core through the public export command. Every history
spends exactly the initial allocation attempt; swap, clear and truncate never
allocate. The clear and truncate Err arms are unreachable for these checked
word bindings. An independent blind derivation matched every tuple, evidence mask and
attempt count, and independently re-derived the swap refusal condition and
the beyond-prefix fail-open behavior from the buffer operations. These finite tests do not broaden provider authority or establish
database parity.
