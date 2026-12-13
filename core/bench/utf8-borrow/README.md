# Borrowing validated UTF-8 bytes

The [worked example](../../../docs/agent-guide.md#validate-text-without-allocating)
binds the whole string and its subrange with `using`. Each query reads the
original descriptor and the range without changing either one.

`utf8_from_bytes` validates an immutable input and returns a `BorrowedStr` on success. On failure it returns the valid prefix length and the length of the invalid subsequence, using zero for a truncated sequence. A view contains two offsets anchored to the exact input descriptor. Getting a subrange or splitting validates its endpoints relative to that view. The original input and view remain available after refusal. The checker rejects a position used with another descriptor or carried across a call on a projected byte range. Native entry points take external bytes and return scalars. The scoped result stays inside checked Vive calls. [Library](../../std/utf8_borrow.vive) · [Checked raw clients](client.vive) · [Exact-descriptor rule and proof](../utf8/Positions.lean)

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation), create both Rust corpora and replay the borrowed callers.

```sh
out=$(mktemp -d)
python3 bench/utf8/check.py "$PWD" "$out/scan"
python3 bench/utf8-view/check.py "$PWD" "$out/range"
python3 bench/utf8-borrow/check.py "$PWD" "$out/scan" "$out/range" "$out/borrow"
```

The borrowed calls must create no owners and attempt no allocations. Inspect `$out/borrow/scoped.vive` for a checked procedure whose anchored result has no inline host layout. It keeps the refusal details local so the C exporter checks the result. The export diagnostic names `BorrowedStr` as selected in that file.

Rust 1.88 supplied 1,362,076 validation results and 28,870 nested-range and split results. Release and fatal ASan/UBSan native runs agreed with both complete oracles. There were 907,991 protected-edge validator inputs and 18,830 protected-edge range inputs. The allocator refused every first allocation and counted zero attempts throughout. Input bytes stayed intact. The reference machine matched 65 validation and 108 range results. Both the checker and the native exporter rejected a forged position, a cross-owner use, a projected constructor and a projected reader. Exporting the scoped result through the C ABI was also rejected. An untraced leak-enabled native replay had no diagnostics; its positive control detected a 73-byte leak. [Replay](check.py) · [Native guard pages and allocator](native.c) · [Reference program](../../tests/integration/ReferenceCases.lean)

Core compiled the candidate tools from `26c81bf25` with Ubuntu Clang 18.1.3. The qualifying tool checkout had reached `c7cb6a58` by the time of the replay; the six intervening files are benchmark evidence. The actual `nativeC` and `vive` ELF build IDs are `e24eb876f21beec0d5e190b0f85c4b80fef1b660` and `e471bc401a092368a837016234da6a6f83dd7231`.

For 4,096 range-query rounds on 65,536 ASCII bytes, the isolated loop used 207,835 instructions in Vive, 232,665 in Rust and 163,850 in C++ with ICU. On mixed text it used 163,291, 168,153 and 123,914. The complete operation includes one validation and all queries. It took 14.13–14.20 µs in Vive and 16.35–17.14 µs in Rust on ASCII. With 64 rounds, Rust took 2.10 µs and Vive took 3.30–3.72 µs. For 4,096 rounds on mixed text the paired Vive/Rust ratios were 0.768 and 1.108 at the two code placements. Borrowing was faster than constructing an owned Vive string in every measured cell. The clock ran complete requests on cached input across two code placements 32 bytes apart. It accepted eight pairs per cell on CPU 78 with sibling 79 idle. [All instruction counts](results/instructions.tsv) · [All paired times](results/elapsed.tsv)

## Inspect the client

From `core/`, run `lake exe vive check bench/utf8-borrow/client.vive`. Follow `borrowed_views` in the [client](client.vive) to see how each subrange keeps the original descriptor. For an executable octet read on an owned string, follow the [multibyte example](../utf8/README.md#inspect-one-multibyte-scalar).

The [original corpus replay](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-borrow/README.md) takes saved validator and range corpora. At `6110b25923` the [validator corpus producer](../utf8/README.md#original-validation-and-timing-study) stops at a stale diagnostic assertion. With the corpus files present, the borrowed replay reaches its final export check. The exporter refuses because the `valid` result must be live on success, while the driver expects the earlier diagnostic about a non-generic procedure. Use the [range replay](../utf8-view/README.md) to check splits of an owned string against Rust.
