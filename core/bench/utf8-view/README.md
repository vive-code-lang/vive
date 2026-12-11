# Borrowed UTF-8 string views

A private `Utf8Str` contains two byte offsets anchored to one shared `Utf8String`. An owner can lend the full string. Checked ranges and splits return offsets into that same owner, including empty views at either end. Each endpoint must fit its parent and lie on a UTF-8 character boundary. Failure leaves the original view live. Acquiring the owner from external bytes still validates and copies those bytes once. [Checked view operations](../../std/utf8_view.vive) · [Owned string construction](../../std/utf8.vive)

## Run the range comparison

From `core/`, run `lake build vive nativeC` and select Rust 1.88.0. The runners write to fresh child directories and need a C compiler with address and undefined-behavior sanitizers.

```sh
export CC=gcc RUSTC=rustc
out=$(mktemp -d)
python3 bench/utf8-view/check.py "$PWD" "$out/ranges"
```

Rust 1.88 supplied 28,870 range queries, including 5,095 valid subranges and 14,030 valid full splits. The checked native client matched the original and both halves on 57,740 normal and allocation-denied calls. A nonempty valid input attempted one allocation to construct its owner. All subsequent view operations allocated nothing. The Reference interpreter matched 216 normal and denied outcomes. The checker and native exporter both refused a client that supplied a second owner with the original view. The three Lean proofs establish nonwrapping relative endpoints, original bytes for a nested window, and byte order after a split. [Rust oracle](stock.rs) · [Native allocation replay](native.c) · [Reference replay](../../tests/integration/ReferenceCases.lean) · [Offset and window proofs](Views.lean)

The instruction comparison isolates 4,096 rounds of checked substring and split queries from validating and constructing the string. On 65,536 bytes, the range loop used 266,270 instructions in Vive, 232,665 in Rust and 163,850 in C++ on ASCII. On mixed text it used 212,510, 168,153 and 123,914. The complete mixed operation used 983,081 in Vive, 1,045,142 in Rust and 935,409 in C++. Each root called its measured loop exactly once, and its inclusive instruction count matched the independently measured loop. The C++ client checks UTF-8 boundaries before taking a `std::string_view` substring. [All eight instruction cells](results/instructions.tsv) · [Checked client](ranges.vive) · [Rust](ranges.rs) · [C++](ranges.cpp)

The [view proofs](Views.lean) check offset arithmetic, nested windows and splits. Run `lake env lean bench/utf8-view/Views.lean` from `core/`. For the recorded instruction comparison using compiler `07792f6d`, Clang 18 and ICU 74.2, see the [measurement recipe](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8-view/README.md). For borrowing external text directly, see [validated byte views](../utf8-borrow/README.md).
