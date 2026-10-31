# One terminal tail, checked twice

The private typed rewrite is runtime-qualified; its native size gate is still
pending. The [protocol](PLAN.md) and five literal holdouts were frozen at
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

Next run `measure.py` against all fresh qualified artifacts. Compare every one
of the eight explicit/original/shared rows under identical Clang flags; retain
all ELF, text, exported-function and generated-C sizes and dynamic dependencies.
Smaller intermediate code is insufficient. No size, timing, whole-agent or
complete-deployment improvement is claimed yet.

[Optimized histories](../../../../../../docs/research/results/module-failure-loops/terminal-sharing/shared.json) ·
[Fresh original control](../../../../../../docs/research/results/module-failure-loops/terminal-sharing/original.json) ·
[Fresh explicit control](../../../../../../docs/research/results/module-failure-loops/terminal-sharing/explicit.json)
