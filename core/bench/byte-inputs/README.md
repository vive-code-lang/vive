# Byte-view inputs

A private native worker can take a live byte view or shared typed slice by value when every instruction in its forwarding graph preserves the descriptor. The worker copies the storage pointer and length. Writing a byte still updates the caller's storage. A typed octet load writes only its result slot on success and leaves all slots intact on refusal. Public buffer addresses, output words, range checks and overlap checks use the existing C ABI.

Use a quoted call argument such as `call read_word "RIFFdata" 0 result ?` to pass immutable bytes directly to a library procedure. Text uses UTF-8. `\xFF` encodes one arbitrary byte and `\0` encodes a zero byte. The view's length excludes the C terminator. The literal requires no allocation or host argument. Add `[offset,count]` after the closing quote to pass a window. Both coordinates count decoded bytes. An invalid window refuses before the callee runs.

The [window spelling proof](../../../proofs/lean/ViveProofs/CoreSyntax/Policy/Transport/Arguments/Stages.lean) shows that splitting off the bounds preserves every character of the parent, including embedded brackets, provided the coordinates contain no opening bracket.

`ByteInputs.preserves_slot` connects the finite plan to actual reference-machine histories, including recursive calls. For a narrowed window, the call machine retains the original descriptor for return. Every position carrying the same actual must return that descriptor. Unknown effects keep the existing pointer parameter.

`aliases.vive` and `host.c` exercise repeated read-only actuals, overlapping read windows, disjoint mutable windows, overlap refusal before a write, caller-owned returned slices, recursive narrowing and writes that precede a deeper refusal. From `core/`, run `lake build nativeC`. Run the plain and instrumented C hosts with a compiler that provides its sanitizer runtime.

```sh
python3 bench/byte-inputs/check.py --cc gcc
python3 bench/byte-inputs/check.py --cc gcc --sanitize
```
