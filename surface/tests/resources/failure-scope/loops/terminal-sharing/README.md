# One terminal tail, checked twice

The private typed rewrite passes runtime and native text-size gates. The
[size report](SIZES.md) retains all eight rows and unchanged complete ELF sizes. The [protocol](PLAN.md) and five literal holdouts were frozen at
`a07b9a09`, before implementation `a4daef32`. Receiver `3fe8d5d9` uses Core tools
built from `ebe20c9f` for both controls and treatment.

The optimized histories pass 120 Reference / 360 native observations. Fresh
explicit cleanup and original-scope controls add 180 / 540, for 300 / 900 across
eleven complete receipts. Native covers O0, O2 and fatal ASan/UBSan with real-file
cleanup; Reference uses the separate scripted model. All source groups still
refuse through the normal loader. Ordinary close-error zero, invalid close
errors, narrowing after close, shadowed bindings and nested-loop returns retain
their independently frozen behavior. The admitted wrong-break control is caught.

The candidate compares typed expressions and actual binding identities, requires
the same marked owner's selected consuming finalizer, and redirects only to the
immediate outer tail of the same loop. It retains original/shared statement
spans and repeats complete ordinary type/custody checking. No nested-loop return
is redirected into the wrong loop. An unused close-result binder may differ;
using that binder in the return prevents sharing.

`probe(..., experimental_loops=True, terminal_sharing=True)` and the internal
emission receiver's `--share-terminals` opt in. Defaults and normal Surface loop
admission remain unchanged. This is neither a source-language feature nor a
proof of general native correctness. Keep this option private unless its
separate size and admission gates justify more.

`measure.py` has now inventoried all fresh qualified artifacts. Compare every one
of the eight explicit/original/shared rows under identical Clang flags; retain
all ELF, text, exported-function and generated-C sizes and dynamic dependencies.
Smaller intermediate code is insufficient. The inventory establishes the
specified text-size result; timing, whole-agent and complete-deployment gains
remain unmeasured.

[Optimized histories](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/terminal-sharing/shared.json) ·
[Fresh original control](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/terminal-sharing/original.json) ·
[Fresh explicit control](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/terminal-sharing/explicit.json)

## Admitted mistakes caught independently

Freeze `b8509526` adds two wrong source transformations using the original
five-case oracles. Receiver `5f0b1677` admits both through Core, then observes
5 instead of the intended 7 for a shadowed binding and 1 instead of 0 for an
inner-loop break. Both policies and emitters pass 8 Reference / 24 native mutant
observations; all 24 native controls detect the differences with identical
cleanup/event/live-owner traces. The intended answers remain unchanged.

[Wrong shadow](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/terminal-sharing/wrong-shadow.json) ·
[Wrong nested break](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/module-failure-loops/terminal-sharing/wrong-nested.json)

This strengthens the independent gate without admitting normal loops. A separate
bounded admission proposal and public CLI corpus come next; retain all existing
custody/error restrictions and the private optimization's default-off boundary.
