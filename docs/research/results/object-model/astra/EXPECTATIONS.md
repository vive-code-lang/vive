# Expectations and their chronology

The authored source assertions are preserved byte-for-byte. They existed in the historical source that was compiled. The public replay's `expected/replay.json` was assembled **after** those runs: its exact stdout strings and diagnostic-code checks are stronger replay checks, not retrospective preregistration. The pinned-handle `expected/pinned.predeclared.txt` is the retained expectation written before that experiment's compilation/execution.

| Control | Functional answer / obligation |
|---|---|
| Copy/move/destruction | Copy assignment leaves both `17` values usable without calling Clone; explicit Clone count 1; consumed owner Drop count 1; forgotten owner contributes no Drop |
| Identity/local address | Borrow of the original compares equal; independent copied local compares unequal; local dereference and synchronous observer return 41; returned borrow identifies the live caller value |
| Callback | The same shared `Cell` reads `(7, 8)` around its synchronous mutating callback |
| Small cross-crate calls | Five paths each return 42 from input 25 and added 17 |
| Loop | Each path returns 22,118,694. Independently expanding the three iterations gives 25 → 2,400 → 230,403 → 22,118,694; no wrap occurs for this input |
| Shared boundary | Sum 42; identity true; retained live caller pointer observes 25 then 26; indirect addition returns 43; pointer cleared before storage ends |
| C++ | Cast alone: zero move constructions; constructing the second object: one move construction; scope exit: two destructors |
| Pinning | Pointee address unchanged after handle transfer; field reads 43 |
| Intended rejections | `invalid_move`: E0382; `invalid_return`: E0515; `invalid_pin`: E0277 in the recorded compiler |

Initial compile-rejection records required exit 1; their exact error codes were observed. The new replay requires the stated code as well, and reports a failure rather than silently accepting another diagnostic. A future compiler's changed diagnostic may require reviewed adaptation; it is not automatically a language-semantic regression.

Assembly/IR observations are exploratory evidence. The historical Rust compiler folded the tiny borrowed/plain/hinted/generic forms to aliased direct bodies in optimized builds, but the replay does not fail if another valid implementation chooses a different shape. The larger loop and opaque call controls distinguish body visibility and declared boundaries. `#[inline(never)]` and C-convention controls are deliberately constrained, not presented as Rust's default.
