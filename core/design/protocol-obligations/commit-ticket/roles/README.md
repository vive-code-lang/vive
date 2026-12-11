# Nominal roles at an observer boundary

The commit-ticket driver can reject three argument-order mistakes during ordinary type checking. Give the site and request number different private record types, return those types from `key`, and accept them at the write and observation adapters. The driver still gets its ticket from the same acquisition and calls the same C provider. The patch applies only to a temporary copy of the library so the two variants can run against the identical client and journal. [Library change](roles.patch) · [Original driver](../client.vive)

## Check where a swap is visible

Install the [pinned Lean toolchain](../../../../README.md#try-it). From `core/`, run `lake build vive nativeC`. The [runner](replay.py) needs Linux, Clang 18, GCC 13 with ASan/UBSan, GNU patch and binutils. It applies the role types to a copy of the [ticket library](../README.md) in the output directory.

```sh
out=$(mktemp -d)
python3 design/protocol-obligations/commit-ticket/roles/replay.py --out "$out"
```

Inspect `$out/commands.json`. The `projection`, `observation` and `write` checks each diagnose `expected SiteId, found RequestNumber`. The `foreign` variant swaps the words after unpacking and passes the type check. Run records for its two-file host show which request the adapter actually observed. In `$out/sizes.json`, compare the `bytes` and `relocations` fields inside `matches_original` to see whether the typed version produces identical object code. [Foreign adapter contract](../../../../std/resource.md#synchronous-foreign-adapters)

The checker now rejects reversing the outputs of `key`, the inputs of the writer, or the inputs of the observer. Each error names the two distinct types. The general `checkCallArgs_named` theorem already requires the declared name and type arguments at every admitted nominal call position. The corollary below applies to arbitrary procedures and roles. [Lean proof](Roles.lean) · [Call argument checker](../../../../Vive/Core/Check/Arguments.lean)

The provider accepts words. If the adapter swaps the two words after unpacking the records, the program still compiles. In the two-file test it queries `(7, 1)` twice and returns that file’s outcome under the original label `(1, 7)`. In this variant `begin`, the stored transaction, and the receipt still contain words. The role checks apply between projection and the two typed adapters. Distinguishing two live requests with the same role also requires keeping the instance tied to its ticket. The finite-refusal theorem in the parent example was checked on the original word-based program. [Two-key observer](../transposed-key.c) · [Original proof](https://github.com/vive-code-lang/vive/blob/9c9df99cffd56ee48ec46d7071beff317f06cd1c/core/design/protocol-obligations/commit-ticket/CommitTicket.lean)

## Native code

The [original comparison](https://github.com/vive-code-lang/vive/tree/ab863dcb2909e7d6cca6cf29d026889c2121175b/core/design/protocol-obligations/commit-ticket/roles) counted all object text for the exported driver and its private workers on x86-64. The release builds had identical instruction bytes and relocations for the original and role-typed drivers. The program with swapped foreign arguments produced different instructions in all five builds. These are code-size measurements.

| C compiler and flags | Original | Nominal roles |
| --- | ---: | ---: |
| Clang 18.1.3 `-O3` | 401 B | 401 B |
| Clang 18.1.3 `-Os` | 383 B | 383 B |
| GCC 13.3 `-O3` | 421 B | 421 B |
| GCC 13.3 `-Os` | 336 B | 336 B |
| GCC 13.3 `-O1` with ASan/UBSan | 6,321 B | 6,832 B |

All five builds produced the same ten journal observations for the original and role-typed driver. Each build also ran both physical outcomes against the original, role-typed and swapped-foreign variants. The runner saves the commands, outputs, emitted C, objects, code-section dumps and relocations in its output directory.
