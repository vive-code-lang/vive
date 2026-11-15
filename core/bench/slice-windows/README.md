# Double-ended slice windows

`slice_windows(data, width)` returns a checked position tied to the exact source slice. A positive width larger than the source makes an empty iterator. Zero width returns the ordinary error exit. Both next methods return a shared slice over the original elements and preserve the position on exhaustion. The remaining length counts starts, so calls can alternate ends without repeating a window. A caller can keep one window alive while taking an overlapping one. [Library](../../std/slice_windows.vive)

The independent client keeps the iterator across an error return, holds the first window while taking the last, and then alternates ends. The native audit checks each returned descriptor and payload address. A sibling descriptor with identical bounds, the enclosing descriptor, and a moved position with a different origin are rejected even when they share backing storage. The public declaration modes distinguish a direct slice anchor from an existing reference-rooted vector iterator. [Client](probe.vive) · [Physical audit](audit.c) · [Rust comparison](stock.rs)

The proof bounds both remaining length and each nonempty window. It proves the actual Reference `openSlice` returns the original subrange and proves the scoped state retains the precise parent slot. [Lean proof](Windows.lean)

From `core/`, run `python3 bench/slice-windows/check.py --sanitize` with the built `vive`, `nativeC` and `declarations` binaries. Select the C compiler with `CC`. On the sealed checker at `1ad79712`, both GCC 13 and Clang 18 matched 3,632 Rust cases, 3,661 native allocation histories and 70 Reference executions. Each host rejected eight invalid programs and checked 652 original windows and 1,204 original payload addresses. Performance measurements are separate.
