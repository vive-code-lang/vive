# Double-ended UTF-8 iteration

`utf8_str_chars` opens a cursor on any checked substring of an owned string. It yields a private `Utf8Scalar`, optionally with its byte index relative to that substring. Forward and reverse calls can alternate on the same cursor. The separate `Utf8ByteIter` yields each encoded byte, so a byte cursor stopped inside a character cannot be passed to a character operation. Both positions stay tied to the exact owner. [Library](../../std/utf8_view.vive) · [Typed caller](client.vive)

The decoder reads ASCII in one step. For a multibyte scalar, each forward step
appends six payload bits. Before the first, second and third steps it keeps
5, 10 and 15 bits respectively, dropping another bit of the lead tag each
time. In reverse, the cursor starts with the last continuation and reads
back to the lead. It saves the new position only after constructing the scalar.
The [Lean proofs](Decode.lean) compare these two assembly orders on 64-bit
words. They assume the indicated width and cover neither validation nor cursor
bounds.

The [character cursor reader](../../Vive/Core/Reference/Library/UTF8/Characters/Reader.lean)
checks the selected Core instructions in both directions. Given a valid UTF-8
interval, a step yields one scalar, advances the corresponding endpoint and
returns the byte offset if requested. Exhaustion leaves the cursor unchanged.
The [UTF-16 reader](../../Vive/Core/Reference/Library/UTF16/Reader.lean) also
checks emission of a pending low surrogate. The
[authored library check](../../../proofs/lean/checks/Authored.lean) applies
these readers to the SDK. These proofs concern the Reference machine.

## Recorded comparison before the decoder change

Rust 1.88 and native Vive agreed on 2,265,840 queries and all 2,313,344 individual index/value records. They include every Unicode scalar in both directions, mixed-width substrings, empty and invalid ranges, and alternation from either end. The native allocator recorded 2,263,896 constructed owners and 11,853 forced denials. Release and untraced fatal ASan/UBSan/LSan runs agreed. The reference interpreter compared 786 outcomes including their complete destination bytes. The checker and exporter both rejected scalar forgery, substitution of a byte iterator, and using a cursor with a different owner. Three 64-bit proofs establish that forward and reverse payload assembly agree for each multibyte width. These proofs concern assembly of an already validated sequence. [Rust oracle](stock.rs) · [Native comparison](native.c) · [Reference replay](../../tests/integration/ReferenceCases.lean) · [Decode proofs](Decode.lean) · [Refusals](refusals.py)

On 65,536 ASCII bytes, a complete reverse character-index traversal took 174.1–174.5 µs in Vive and 91.5 µs in Rust. With mixed text it took 204.2–204.9 µs and 113.7–144.6 µs. The clock includes validation, construction of the owner, iteration, writing every result to the destination, and destruction. Input setup and independent final destination verification are outside the clock. Forty-eight cells each admitted eight pairs on CPU 78 with sibling 79 idle. The reverse ASCII shortcut reduced the isolated loop from 3,932,194 to 3,276,834 instructions on ASCII and from 2,949,154 to 2,830,370 on mixed text. The mixed forward loop increased from 2,465,826 to 2,510,882. Rust used 1,769,500 and 1,171,484 instructions for ASCII and mixed reverse iteration. [Full instruction counts](results/instructions.tsv) · [All paired timings](results/elapsed.tsv)

## Run the iterator and rejection checks

From `core/`, run `lake build vive nativeC` and select Rust 1.88.0. The runners write to fresh child directories and need a C compiler with address and undefined-behavior sanitizers.

```sh
export CC=gcc RUSTC=rustc
out=$(mktemp -d)
python3 bench/utf8-iter/check.py "$PWD" "$out/items"
lake env python3 bench/utf8-iter/refusals.py "$PWD" "$out/rejected"
```

Run `lake env lean bench/utf8-iter/Decode.lean` from `core/` for the scalar assembly proofs. For the recorded three-way instruction comparison using `07792f6d` and ICU 74.2, see the [cost recipe](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-iter/README.md).
