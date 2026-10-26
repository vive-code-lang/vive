# Tagged result boundary control

Before extending Surface with `Result`, keep a returned error distinct from a scalar trap. This hand-authored Core fixture returns two named words: tag 0 with a success payload, or tag 1 with error code 7. Both alternatives are ordinary successful returns at the Core ABI. Its private failure path returns false and publishes neither word. This tests a candidate representation; it does not implement Surface `Result`, choose a universal error policy or change scalar-0's existing ABI.

`Reference.lean` uses the existing public `runHostObserved` API and its named outputs. Core's word-only `nativeC reference` CLI intentionally accepts a single result; it is not the multi-result reference route. The C harness supplies two distinct aligned writable result pointers and checks that both remain unchanged on failure.

Independent cases: input 0 returns tag 1 / payload 7; inputs 1 through 10 return tag 0 / the input; 11 and larger words take the private failure path. Clang and GCC each passed 16 named-output reference cases and 48 native observations at `-O0`, `-O2` and with AddressSanitizer/UndefinedBehaviorSanitizer. An admitted mutation changes only the success tag; the independent oracle detects the incorrect alternative even though the payload is unchanged. Input admission, result representation, ordinary failure and modeled/native faults remain separate contracts.

```sh
python3 surface/tests/outcomes/replay.py --cc clang --lake /path/to/pinned/lake --artifacts /tmp/surface-outcomes --report /tmp/surface-outcomes.json
```

Use Core's pinned toolchain and build `vive` and `nativeC` first. The fixture deliberately uses a private Core `err` path as the candidate trap transport; it does not inject a modeled machine fault or a native fault. The two result pointers are distinct, valid and writable. No resource-valued result, automatic cleanup, production ABI choice or language-level Result implementation is established by this control.

The [retained observations](../../../docs/spec/results/surface-outcomes.json) keep both compiler/reference runs and the mutation result, with their exact finite scope.
