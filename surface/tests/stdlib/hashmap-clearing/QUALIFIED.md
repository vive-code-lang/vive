# Checked word-map clearing

The [typed client](application.vive) replays these histories with `std.map`.
See the [map controls](../hashmap/README.md) for commands.

## Draft qualification

Five independent [histories](CASES.json) run through the ordinary public
[Source client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/hashmap-clearing/application.vive). The client is mode-dispatched and keeps one
owned map per mode: mode 0 clears a small table and reinserts into the
retained backing; mode 1 clears after a growth rehash and shows the larger
capacity is retained across the drain and reused; mode 2 clears an already
empty map without changing anything; mode 3 is the packet's only refusal
history - the initial allocation is denied, since the Core drain requests no
allocation and the clear Err arm is unreachable for this binding; mode 4
clears full-word boundary keys and restores them. The third
tuple word is the post-clear live capacity.

| Check | Actual exit and scope |
| --- | --- |
| Provider plans | pinned map_clear singleton Done(0)/Refused(0) edges with the retained owner before the client was authored |
| Preparation probe | 0 for both emitted Core modes and five Reference rows; no derivation corrections were needed |
| Corrected focused run | 0, eleven methods, 53.178 s, including the plan, S_ENTRY refusal, both call modes, Core admission, and per-history allocation attempts |
| Reference | 0, ten observations (five histories across inline and shared) |
| Native | 0, 18 commands and 30 observations through inline/shared O0, O2, and ASan+UBSan |
| Cleanup | Six native hosts retired, 1257472 allocated bytes |

The frozen fixture is at `83322da41`. The tested Source, facade and test files
are recorded at `75ffcce30` and the existing tools were built from `bc6e03264`.
The standalone Source run command exits 2 for this provider-linked application;
the supported path emits Core through the public export command. Clearing
itself never attempts an allocation, so every history spends exactly the
initial backing attempt except the growth history, which spends a second on
its rehash. An independent blind derivation and the Sol audit both matched
every tuple, hash placement and attempt count. These finite tests do not
broaden provider authority or establish database parity.
