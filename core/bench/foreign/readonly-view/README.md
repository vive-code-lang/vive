# Synchronous foreign byte inputs

A private trusted C leaf can declare that it borrows immutable bytes for the duration of its call. The host must grant the declaring module.

```text
private foreign trusted nounwind noescape proc read c ff_read_bytes in input:bytes mode:word out?:word ok = out err =
```

The provider receives `const uint8_t *data, size_t length` in place of each incoming byte view. Its remaining word parameters and selected word outputs keep the ordinary foreign calling convention. The view must be live on both exits. An invalid subrange refuses before the provider runs. An empty range can carry a null pointer.

The provider must limit its accesses to the borrowed bytes, preserve them, and keep the pointer inside the duration of the call, including when it refuses. A C function accepting a string may require a checked range that includes its terminator. The `capture.c` case deliberately saves the pointer on refusal and observes it while its backing is still live. Core preserves the caller’s output, but the trusted C code can break its promise. The hosted Reference evaluator requires an external model to interpret the call.

From the built Core directory, run the native and direct-frontend checks.

```sh
python3 bench/foreign/readonly-view/check.py --cc clang-18
lake env lean --run bench/foreign/readonly-view/frontend.lean
```

The native matrix covers whole views, nested subranges, mutable-to-immutable reborrows, overlapping read-only inputs, short and empty spans and exit-specific word outputs. The Lean driver checks the IR obligation and the Reference boundary.
