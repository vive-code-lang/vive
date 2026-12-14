# Resize with a producer

Rust 1.88 `Vec::resize_with` reserves before calling its producer and retains the prefix already produced if the producer unwinds. Vive exposes those steps through a private checked cursor. The caller reads the returned count, produces and offers each value, and closes the cursor on completion or interruption. On an exhausted cursor, a put returns the offered owner unchanged. Shrinking uses forward suffix disposal and therefore requires a disposable element. [Implementation](../../std/vector_resize.vive) · [Rust 1.88 implementation](https://github.com/rust-lang/rust/blob/1.88.0/library/alloc/src/vec/mod.rs#L2825)

The owning-element fixture compared 324 cases with safe Rust, including real producer unwinding, over-capacity requests, empty and shrinking inputs, and offers after completion. It checked 3,560 native allocation histories, 38 Reference exits, and three checker refusals. Each native release records the original allocation ordinal and both payload words. The Rust fixture also checks surviving payload addresses. In six cases the requested growth from one slot to two left capacity two in Vive and four in Rust. [Vive caller](trace.vive) · [Rust caller](stock.rs) · [Allocation and refusal checks](check.py)

On the measured 4,096-element fixtures, growing by one from a full vector took 235 instructions for Vive words and 275 for Rust words. For two-word heap payloads, Vive’s 16-byte owner descriptor took 66,695 instructions and Rust’s 16-byte `Box<[u64]>` took 66,761. The 8-byte `Box<[u64; 2]>` control took 33,818. With one or more spare slots, adding one owner took 265, 259 and 253 instructions respectively. Growing from 4,096 to 8,192 words in already reserved storage took 4,039 instructions in Vive and 3,113 in Rust. The counts isolate the resize call under eager dynamic linking with Clang 18.1.3 and Rust 1.88. [Rust cost client](cost.rs)

The [typed workload](cost.vive) exports `resize_words` and
`resize_owners`. Pass `n, cap, target, seed` with room for the initial
`n` items. It folds the number of completed producer calls and then
the surviving tags in reverse. A refused producer closes the partial
cursor before disposing of the vector. The measurements above used the
earlier workload.

## Check the partially produced vector

The typed [fixture](trace.vive) recovers the vector after the producer stops and reads each surviving payload. The observer compares the digest and the order of releases. The output directory comes first and the compiler checkout comes second. From `core/`, follow the [collection setup](../collections/README.md#check-the-operation) and run the probe.

```sh
lake env python3 bench/vector-resize/check.py "$(mktemp -d)/vector-resize" "$PWD"
```
