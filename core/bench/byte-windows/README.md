# Call-scoped byte windows

A checked call can pass a byte range directly to a procedure that takes `bytes` or `mutbytes`.

```vive
call decode input[pos,n] output[0,n] written else refused
```

`pos` and `n` are word registers or unsigned 64-bit literals. All bounds use the caller's entry values for that instruction. Each range must satisfy `pos <= parent.len` and `n <= parent.len - pos`. If any range fails, the call takes its ordinary refusal edge before transferring arguments or performing callee effects. An empty range at the end is valid, including an empty null-backed parent. The implementation keeps the parent's pointer for an empty window.

The callee sees byte zero at the start of a nonempty range and cannot read or write outside that range. It may pass a narrower window to another checked procedure. The descriptor lives only for the call and the caller regains the full view on either ordinary return. Completed writes remain visible if a later operation refuses or faults. Multiple read-only formals may share a view. A writable view may share its parent slot with another byte argument when their half-open ranges are provably disjoint. The checker recognizes literal endpoints, a literal zero count, and a prefix whose count is the next window's start. A writable argument still requires a mutable parent.

For example, a decoder can pass `coeff[0,512]` and `coeff[768,32]` to two mutable formals. The caller retains one coefficient buffer. If either range exceeds it, the existing preflight takes the refusal edge before the decoder writes anything.

The same rule admits `call exchange buf[0,n] buf[n,n] n ?` with a runtime word `n`. The suffix check validates the prefix before the native call. The compiler emits one start check and one remaining-capacity check. For two independent positions, `swap_after` checks the ordering once and passes the requested offset within the suffix. An unchecked pair that may overlap is rejected at the call with both offending windows in the diagnostic. [Complete swap routines](split-at.vive) · [FFmpeg backpointer copy](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/avutil/backptr/README.md)

Window admission and an ordinary callee refusal reach the same label. The checker therefore requires the two paths to agree on ownership. For example, a windowed call cannot consume a passed owner on ordinary refusal. Such a routine can preserve the owner on refusal, or the caller can use the existing whole-view call. The `?` form follows the same rule. An uncatchable callee fault unwinds normally. Exported C signatures use the existing byte-view ABI.

From `core/`, run:

```sh
VIVE_LIBRARY_ROOT=.. lake env lean --run bench/byte-windows/Reference.lean tests/fixtures/media/png.vive
python3 bench/byte-windows/native.py --sanitize
```

The [PNG fixture](../../tests/fixtures/media/png.vive) exercises the five filter modes on offset windows and truncation before output. The native driver exercises protected pages, transitive narrowing, sibling writes, zero and overflowing ranges, refusal and fault, and checked owner release. `Vive.Core.ByteWindows` proves containment, representable nonempty child addresses and compatibility of the admitted sibling loans. `supplied_guard` identifies a retained check on the same parent that implies each omitted prefix check. The C emitter and foreign memory remain trusted.

The [one-byte visitor](visitor.vive) lends a bounded, mutable window of the
caller's byte storage to a generic callback with its logical index. If the
window is out of bounds, the callback never enters. If the callback writes
then refuses, both its write and its returned error remain visible. The
guard-page host reuses Surface's [F03 fill-prefix and M11 write-then-refuse
histories](../../../surface/tests/libraries/mutable-bytes/CASES.json) and checks a
nonzero start. The traversal is serial and each call receives an external
byte view. [Native receiver](host.c)

The Lean proof follows the interpreter's actual call step. Every live byte argument in the callee comes from the corresponding caller slot, keeps its region, and stays inside its parent’s byte interval. When the caller supplies disjoint parent views, no valid addresses in the two callee views can coincide. The result includes empty windows and repeated argument slots. [Interpreter and address proofs](../../Vive/Core/Reference/CallCustody.lean) · [Call argument preparation](../../Vive/Core/Reference/Preparation.lean)

The guard-page host ran on macOS arm64 and Linux x86-64 and i386. It tests word offsets above 32-bit `size_t` before host narrowing. The same fixture cross-linked for x86-64, ARM64 and i386 Windows with the Windows virtual-memory APIs. Execution on Windows remains unverified.
