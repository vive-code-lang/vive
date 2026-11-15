# Storage boundary regression cases

The paired conformance runner executes these cases with Core's pinned Lean toolchain, its reference interpreter and freshly emitted C. Build the two Core executables, then run the replay from the repository root:

```sh
(cd core && lake build vive nativeC)
python3 core/spec/storage/replay.py
```

The scalar fixture combines formula-table fallback, literal lookup, division and zero-divisor preservation. The byte-map fixture checks fifteen success, preflight, refusal and fault outcomes, including captured words, in-place 24-bit elements, byte order and two synchronous read-only reborrows. Its mapper changes the captured argument locally, so the second element checks that the original context is copied again. The reference check distinguishes ordinary refusal from a fault and observes the completed output prefix. The native host additionally checks overlapping readers, a partial writer overlap, a null nonempty view and a result alias. Failed C calls preserve the scalar result and the host bytes that were not written.

The layout-family fixture checks all four combinations of the two record field orders in both reference execution and freshly emitted native C.

The negative fixture rejects a division whose remainder would overwrite a word with a live read loan. These checks cover Core behavior and its C adapter; they do not implement or validate Surface lowering.
