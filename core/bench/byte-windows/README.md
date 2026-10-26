# Call-scoped byte windows

A checked call can pass a byte range directly to a procedure that takes `bytes` or `mutbytes`.

```vive
call decode input[pos,n] output[0,n] written else refused
```

`pos` and `n` are word registers or unsigned 64-bit literals. All bounds use the caller's entry values for that instruction. Each range must satisfy `pos <= parent.len` and `n <= parent.len - pos`. If any range fails, the call takes its ordinary refusal edge before transferring arguments or performing callee effects. An empty range at the end is valid, including an empty null-backed parent. The implementation keeps the parent's pointer for an empty window.

The callee sees byte zero at the start of a nonempty range and cannot read or write outside that range. It may pass a narrower window to another checked procedure. The descriptor lives only for the call and the caller always regains the original full view on a normal return. Completed writes remain visible if a later operation refuses or faults. Existing authority rules apply to the parent actual. Multiple read-only formals may share a view, including a mutable view temporarily read as immutable. A mutable formal requires a unique actual, even when the caller spells two disjoint or empty windows on that parent.

Window admission and an ordinary callee refusal reach the same label. The checker therefore requires the two paths to agree on ownership. For example, a windowed call cannot consume a passed owner on ordinary refusal. Such a routine can preserve the owner on refusal, or the caller can use the existing whole-view call. The `?` form follows the same rule. An uncatchable callee fault unwinds normally. Exported C signatures use the existing byte-view ABI.

From `core/`, run:

```sh
lake env lean --run bench/byte-windows/Reference.lean
python3 bench/byte-windows/native.py --sanitize
```

Pass the path to `ports/ffmpeg/png.vive` as a trailing argument to the Lean reference driver to check the five PNG filter modes on offset windows and truncation before output. The native driver exercises protected pages, transitive narrowing, zero and overflowing ranges, refusal and fault, and checked owner release. `Vive.Values.ByteWindows` proves containment, representable nonempty child addresses and preservation of compatible loans in the Lean range model. The C emitter and foreign memory remain trusted.

The guard-page host ran on macOS arm64 and Linux x86-64 and i386. It tests word offsets above 32-bit `size_t` before host narrowing. The same fixture cross-linked for x86-64, ARM64 and i386 Windows with the Windows virtual-memory APIs. Execution on Windows remains unverified.
