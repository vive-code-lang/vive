# Checked maps over packed bytes

<!-- vive:check -->
```vive
fn invert(edit sample:word)
  sample = sample ^ 255

pub map invert_samples u8 u16le invert
```

`invert_samples` is an ordinary public procedure with `src:bytes`, `dst:mutbytes`, and a vacant word result. It reads each unsigned source element, calls `invert`, and writes the transformed value in the destination layout. Use `u8` or a 16-, 24-, 32-, 48- or 64-bit width with an `le` or `be` suffix. `u24be` and `u24le` access exactly three bytes even when an element ends at the end of a page.

Name the mapper as you would at a call site. After `import lookup as cache`, `cache.invert` selects the imported procedure even when this file defines its own `invert`. Use `./vive signature FILE --entry invert_samples` to inspect the generated procedure. For several layout combinations, [select the layouts from a static table](../../spec/SPEC.md#expanding-a-family-of-layouts).

Omit `pub` to keep the generated procedure private. If the mapper requires spawn authority, append `!{spawn}` after the options on a public map. A private map infers the requirement unless you write an explicit bound.

`map scale inplace u16le multiply with word` gives `scale` one exclusive `plane:mutbytes`, a `context:word` and a vacant `out?:word`. The mapper receives the sample and a fresh copy of `context` on every call. The mapper can update its local copy. `with word` also works with separate source and destination views, and an in-place map may use a one-argument mapper.

`map translate inplace u8 lookup with bytes` passes the same read-only byte view to every call of `lookup(sample:word, table:bytes)`. It works with separate output, too. The table may share storage with a read-only source. It must be disjoint from the mutable destination. A lookup refusal leaves the current element unchanged and preserves the prefix already written.

A separate-output map may read its input elements in reverse order. For example,
`map flip reverse u24be u24le word_identity` writes the final source element
first and preserves the byte order declared for each element. The destination
cursor always advances. Captured words follow the ordinary map rule and can be
used with reverse traversal. Reverse maps require distinct input and output
views. An in-place reverse is rejected. A checked caller can pass an exact
window to reverse only the active part of a larger buffer.

After checking both lengths, a reverse map initializes its countdown from
the source element count. Each step decrements it before reading. The
[three-byte narrowing example](reverse.vive) can refuse after writing a
prefix. From the repository root, run
`./vive coverage core/bench/byte-map/reverse.vive narrow` to inspect
`renderedViews` for the speed and size profiles.

An incomplete source element or insufficient destination space refuses before any write. A mapper refusal, fault or out-of-range destination value leaves the current element untouched and retains the successfully written prefix. A successful call returns the number of destination bytes written. Both byte views remain with the caller on either normal exit. The C ABI checks mutable aliasing when the program enters the host boundary.

Core elaborates the declaration into an ordinary checked source loop. Both reference execution and native emission use that body. The loop uses one checked layout read and one checked layout write per element. Forward copies and byte-order conversions can specialize the checked loop header. [Forward endian maps](FORWARD16.md)

Run the reference and native comparisons from `core/`.

```sh
lake env lean --run bench/byte-map/Reference.lean
python3 bench/byte-map/native.py --sanitize
python3 bench/byte-map/reverse.py
```

The registered FFmpeg Netpbm experiment measures the 16-bit path in the resident decoder and in the complete CLI. [Measurements and raw groups](NETPBM-RESULTS.md)
