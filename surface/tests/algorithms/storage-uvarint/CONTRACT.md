# Ascending DefraDB storage keys

The selected reader takes a borrowed byte slice. It returns a named outcome
with the consumed width and unsigned 64-bit value, or an ordinary missing
outcome for empty or truncated input. A wrapper reads a checked half-open window
and traps on invalid endpoints. The Rust storage utility retains the original
suffix, exact error messages and signed-key conversion. Its encoder stays stock.

The [pinned DefraDB implementation](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/keys/utils/mod.rs)
accepts these representations, including leading zeroes.

| First byte | Consumed width | Decoded value |
|---|---:|---|
| 00–EF | 1 | First byte |
| F0–F7 | 2 | 240 + 256 × (first byte − F0) + second byte |
| F8–FF | 2–9 | Remaining 1–8 bytes in big-endian order |

The [literal cases](cases.json) cover every long width, compact endpoints,
high bits, accepted redundant representations, suffixes, incomplete input and
checked windows. Run both ordinary Surface call modes against these cases
through checked Core, Reference and native. Independently run the existing
[storage consumer cases](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/tests/upstream/uvarint.rs)
against stock and the selected reader. Observe that Rust returns a slice into
the original buffer, publishes the exact error, and preserves all read-only
bytes. Keep the existing Core implementation available for comparison. A
passing reader qualifies this storage-key function and its tested callers.
