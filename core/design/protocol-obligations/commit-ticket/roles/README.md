# Nominal roles at an observer boundary

The commit-ticket driver can reject three argument-order mistakes during ordinary type checking. Give the site and request number different private record types, return those types from `key`, and accept them at the write and observation adapters. The driver still gets its ticket from the same acquisition and calls the same C provider. The patch applies only to a temporary copy of the library so the two variants can run against the identical client and journal. [Library change](roles.patch) · [Original driver](../client.vive)

The checker now rejects reversing the outputs of `key`, the inputs of the writer, or the inputs of the observer. Each error names the two distinct types. The general `checkCallArgs_named` theorem already requires the declared name and type arguments at every admitted nominal call position. The corollary below applies to arbitrary procedures and roles. [Lean proof](Roles.lean) · [Core checker](../../../../Vive/Values/Check/Resolve.lean)

The provider accepts words. If the adapter swaps the two words after unpacking the records, the program still compiles. In the two-file test it queries `(7, 1)` twice and returns that file’s outcome under the original label `(1, 7)`. In this variant `begin`, the stored transaction, and the receipt still contain words. The role checks apply between projection and the two typed adapters. Distinguishing two live requests with the same role also requires keeping the instance tied to its ticket. The finite-refusal theorem in the parent example was checked on the original word-based program. [Two-key observer](../transposed-key.c) · [Original proof](../CommitTicket.lean)

## Native code

The table counts all object text for the exported driver and its private workers on x86-64. The release builds had identical instruction bytes and relocations for the original and role-typed drivers. The program with swapped foreign arguments produced different instructions in all five builds. These are code-size measurements.

| C compiler and flags | Original | Nominal roles |
| --- | ---: | ---: |
| Clang 18.1.3 `-O3` | 401 B | 401 B |
| Clang 18.1.3 `-Os` | 383 B | 383 B |
| GCC 13.3 `-O3` | 421 B | 421 B |
| GCC 13.3 `-Os` | 336 B | 336 B |
| GCC 13.3 `-O1` with ASan/UBSan | 6,321 B | 6,832 B |

All five builds produced the same ten journal observations for the original and role-typed driver. Each build also ran both physical outcomes against the original, role-typed and swapped-foreign variants. The runner saves the commands, outputs, emitted C, objects, code-section dumps and relocations in its output directory. Run from the Vive checkout with the Core tools built, GNU patch and binutils, and the listed C compilers. [Replay](replay.py)

```sh
python3 core/design/protocol-obligations/commit-ticket/roles/replay.py --core core --lean "$(command -v lean)"
```
