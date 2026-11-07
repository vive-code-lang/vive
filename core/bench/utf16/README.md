# Checked UTF-16 conversion

`Utf16Unit` stores two octets and accepts every 16-bit code unit, including isolated surrogates. The strict constructor refuses an unpaired surrogate. The lossy constructor emits U+FFFD and resumes at the next unconsumed unit. The encoding iterator borrows its source text. Cloning the iterator preserves its pending surrogate.

From the repository root, run the following with Rust 1.88 and a built Core issuer. Each command writes into a fresh output directory.

```sh
python3 core/bench/utf16/check.py "$PWD/core" /tmp/vive-utf16
python3 core/bench/utf16/ownership.py "$PWD/core" /tmp/vive-utf16-ownership
```

The Rust oracle checks scalar encodings, malformed unit sequences and allocation refusals against release and sanitized native code. The checker also replays boundary cases in Core Reference. The ownership controls cover attempts to combine an iterator or view with a different source string. [Text coverage](../../std/coverage/TEXT.md)
