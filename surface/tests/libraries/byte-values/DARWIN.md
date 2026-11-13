# Direct Bytes projections on Darwin arm64

All 32 byte histories frozen at `3aad5a6be` passed on the M5 Max using the
published Surface compiler at `1e45a9b0e`. The public `./surface/vive` CLI
returned the 19 frozen APIs and emitted checked Core for both call modes.

| Requested call mode | Core Reference | Apple Clang 21 O0 | Apple Clang 21 O3 |
|---|---:|---:|---:|
| Inline | 32 | 32 | 32 |
| Shared | 32 | 32 | 32 |

Both modes used the same 20 readonly and 12 mutable cases. The native receiver
compiled the published pointer signature into each C unit, then called it with
a byte pointer two bytes into the backing allocation. Every recorded output,
byte and adjacent canary matched. A trap left each distinct output sentinel
intact, including the narrow read that trapped after a successful write.
The Reference receiver checked all returned word, fault, allocation and final
region fields it recorded. The runtime used macOS 26.7.3 arm64, the local Core
Lean 4.19 toolchain and Apple Clang 21.0.0. All 76 native libraries were retired
after use. This study did not measure runtime or compiler speed.

All 12 frozen Source refusals had their expected diagnostic codes. Seven
additional review controls covered scalar and record roots, a raw edit read,
compound and nested typed indices, and both raw experimental-library projection
spellings. The two raw profile cases were refused. Across the compiler change,
all 24 old Words Core texts and 12 API replies matched byte for byte.

The [Darwin packet](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/byte-values-darwin-20261113.tar.gz)
contains the receiver, frozen inputs, generated Core, commands, observed results
and old/new Words products. Restore and inspect the saved observations with

```sh
python3 scripts/artifacts.py restore byte-values-darwin --from release
root=.research-cache/evidence/pattern-in-scope/byte-values-darwin-20261113
python3 -O "$root/review_saved.py" "$root"
```
