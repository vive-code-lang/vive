# Formatting and serialization

The checked libraries operate on bytes. No foreign grant is needed. In a [package](../design/packages.md), select the modules you use.

```toml
[dependencies]
std = { modules = ["format", "json", "serialization"] }
```

## Decimal words

`format_decimal value → data` returns the unsigned decimal form in an owned `buffer<u8>`. `format_signed value → data` interprets the same word as a signed 64-bit integer. Both produce the shortest representation without a terminator. Drop the buffer when finished.

For existing storage use `ascii_write_decimal dst at value → next`. Parse an unsigned field with `ascii_decimal src limit → value`. It rejects overflow, empty input, signs and trailing characters.

## JSON strings

`json_quoted_len src → size` validates UTF-8 and counts the complete quoted representation. `json_quote src dst at → next` checks room before it writes. It escapes quotation marks, backslashes and control bytes.

`json_unquote src at dst → next size` decodes one string from the indicated input position into the destination prefix. It handles short escapes, UTF-16 surrogate pairs and literal UTF-8. It refuses malformed UTF-8 and unpaired surrogates. The destination can contain a partial result after refusal. On success `next` is the input position after the closing quote and `size` counts output bytes. Callers parsing a complete token can compare `next` with the input length. These operations handle string tokens only.

## Binary frames

`frame_write src dst at → next` stores a canonical unsigned LEB128 length followed by the original bytes. It checks space for the entire frame before writing it. `frame_read src at → first count next` validates the length and complete payload. It returns indices so callers can borrow the original payload as `src[first,count]`. An empty payload occupies one zero byte.

`uleb64_read src at → next value` decodes one canonical unsigned word. It refuses redundant or overflowing encodings. `uleb64_write dst at value → next` and `uleb32_write dst at value → next` encode a word directly. A short write can leave an encoded prefix. The 32-bit operation rejects values outside its range.
