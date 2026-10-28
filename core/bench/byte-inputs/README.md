# Byte-view inputs

A private native worker can take a live byte descriptor by value when every instruction in the reachable forwarding graph preserves it. The pair holds the storage pointer and length. Writing a byte still updates the caller's storage. Public buffer addresses, output words, range checks and overlap checks use the existing C ABI.

`ByteInputs.preserves_slot` connects the finite plan to actual reference-machine histories, including recursive calls. For a narrowed window, the call machine retains the original descriptor for return. Every position carrying the same actual must return that descriptor. Unknown effects keep the existing pointer parameter.

`aliases.vive` and `host.c` exercise repeated read-only actuals, overlapping read windows, disjoint mutable windows, overlap refusal before a write, caller-owned returned slices, recursive narrowing and writes that precede a deeper refusal. Run the two native grades with the matching compiler and C sanitizer runtime.

```sh
python3 core/bench/byte-inputs/check.py --cc clang
python3 core/bench/byte-inputs/check.py --cc clang --sanitize
```
