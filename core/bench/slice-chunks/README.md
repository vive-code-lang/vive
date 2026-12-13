# Shared slice chunks

`slice_chunks` and `slice_rchunks` partition the source from opposite ends. Their position exposes both iteration directions and the remaining count. The exact constructors omit the short part and allow the caller to borrow it before iteration, after exhaustion, or across a later step. Every returned view stays tied to the original slice descriptor. Width zero takes Vive's ordinary refusal exit. Rust panics for each of the four zero-width constructors. [Library](../../std/slice_chunks.vive)

Use `slice_chunks_exact(data, width)?` to open an exact cursor. `slice_chunks_exact_len(data, iter)?` and `slice_chunks_exact_remainder(data, iter)?` read both arguments. To stop at exhaustion, declare a vacant `view` and use `if !try invoke slice_chunks_exact_next(data, edit iter, view) break` inside the loop. Release `view` before reusing the slot. The same grants apply to ordinary chunks and reverse steps.

The two opaque cursor types distinguish ordinary chunks from exact chunks. Both exact and ordinary positions use the checked word `divmod` once at construction, then keep the unread count. A reverse chunk iterator produces full chunks starting at the original right edge, with any short chunk on the left. The library stores word positions only. [Proof](Chunks.lean)

The Rust fixture records the relative offset and length of every returned subrange. Native checks compare the original owner payload address and contents for every resident. The separate Reference check runs the same client, including ordinary refusal. Exact remainders stay live across iteration and are read after the position has been dropped. [Checked client](probe.vive) · [Rust fixture](stock.rs) · [Physical audit](audit.c)

From `core/`, run `lake build vive nativeC` and select Rust 1.88. Run `CC=gcc python3 bench/slice-chunks/check.py --sanitize`. To edit each chunk, follow the [mutable visitor](mutable/README.md). For random row access, see [indexed rows](rows/README.md).

The recorded Draft 42 runs with GCC 13 and Clang 18 matched 10,320 stock Rust cases, 10,375 native histories and 113 Reference executions. Each checked 5,155 returned ranges and 7,474 resident payload addresses. [Traversal timings on resident inputs](traversal/README.md)
