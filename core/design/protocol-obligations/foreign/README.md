# Who owns a cursor after a failed close?

A Rust close can consume a file and still report an error. It can also report an error while leaving the file open. The example provider implements both. The caller needs the ownership rule for each ordinary result. [Rust provider](../../../bench/foreign/files.rs) · [Core cursor binding](../../../examples/resource/cursor.vive)

The injected `discard_after_refusal` procedure lives in a copy of the trusted provider module. It unpacks a `Cursor`, calls the retaining `vf_try_destroy` leaf and drops its remaining word on refusal. Core accepts this source. The native wrapper reports failure with one descriptor still open and zero destructor calls. A POSIX `dup` confirms the descriptor is live before the test observer reclaims it. The actual shipped cursor binding repacks the retained handle.

Application policy can use a separate module with an opaque `Cursor` field. Unpacking its own `Reader` yields a `Cursor`. Explicitly dropping that value, leaving it in a local at return, or trying to unpack its private representation is a source error. The policy can repack it, retry it or consume it. Only the module defining the raw foreign leaves receives a host grant. [Reader policy](../../../examples/resource/reader.vive)

All five clients ran against the real Rust provider with GCC 13 and Clang 18. In the retaining-close case:

| Client | Returned | Destructor calls at return | Open descriptors at return |
| --- | --- | ---: | ---: |
| Injected lossy binding | Error | 0 | 1 |
| Direct retry then close | Error | 1 | 0 |
| Separate Reader policy, retry then close | Error | 1 | 0 |
| Reader reads after refusal and closes | Success, byte 11 | 1 | 0 |

The complete 40 native calls also cover successful close, acquisition refusal and a consuming close that returns an error. The direct and separate-policy retry entries have identical machine text **and** call relocations, 113 bytes with GCC 13 `-O2` and 70 with Clang 18 `-O3`. These sizes cover the two entries on x86-64 Linux. [Raw observations](native.tsv) · [Observer](observe.rs)

The binding must accurately describe which handle its provider keeps on each return. It is also responsible for converting a raw word into an opaque resource. Isolating that conversion lets the ordinary resource checker reject loss in the policy above it.

Run from `core/` on Linux with Rust, GCC 13, Clang 18 and GNU binutils.

```sh
lake build vive nativeC
python3 design/protocol-obligations/foreign/check.py --out /tmp/vive-retained-file
```

## Which file can an adapter write?

An input name can refer to one file when a decoder opens it and another when it opens the output. In the Linux encoder at `427195f`, redirecting an input symlink between those two opens made a successful encode overwrite its own 4,673-byte input. The same command refused a genuinely distinct destination because it had become the new target of the symlink. The diagnostic encoder released all five handles it acquired on the first path and all three on the second.

The file identity model lets a directory entry change between any two adapter operations. Lean proves that a policy seeing only the later input lookup and the destination can protect the originally opened input only by denying every write. An adapter that saves a token at acquisition can accept exactly the distinct destinations if and only if that token distinguishes the possible live object identities. [File identity model and proofs](FileIdentity.lean)

In the model, admission returns a writer for the same output object that passed the comparison. Any finite sequence of writes through admitted writers preserves the contents of every protected input, even with intervening renames. The theorem assumes the host keeps those object identities stable while their handles are held. It covers the declared set of inputs. An adapter that later opens another image or plane must check it against the live output at acquisition. A separate `unlink(path)` after an earlier identity check can remove a different writer’s replacement. Run `lake env lean design/protocol-obligations/foreign/FileIdentity.lean` from `core/`.
