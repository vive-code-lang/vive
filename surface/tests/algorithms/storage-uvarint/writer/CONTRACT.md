# Canonical ascending key writes

The Surface entry takes one initialized mutable byte slice and an unsigned
64-bit word. Its result is the number of bytes written. The writer checks that
the entire encoding fits before its first store. A short slice or invalid
half-open window traps and leaves its backing and caller result untouched.
A successful call preserves every byte outside the written prefix.

Match the [pinned Rust storage encoder](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/keys/utils/mod.rs).
Values 0–239 encode themselves. Values 240–2,287 take two bytes carrying the
biased value. Larger values take a width marker followed by the shortest big-
endian payload that represents the word. The existing [Surface reader](../source.vive)
accepts redundant long forms and canonical forms. Writing a decoded redundant
form produces its canonical bytes.

Freeze the [standalone and window controls](cases.json) before implementing the
writer. Exercise both Surface call modes, checked Core, Reference and native.
Run the real Rust storage crate with (1) the original encoder/reader, (2) the
existing Core controls, and (3) both ends supplied by Surface. Preserve an
existing Vec prefix, suffix pointer identity after decode, exact public errors,
signed ordering, document keys and concatenation. Rust must provide initialized
mutable bytes to the generated binding. The normal port stays independent of
this integration receiver.
