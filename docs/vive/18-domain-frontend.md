# First development milestone: checked numeric domains

> **Historical checkpoint from October 2026.** Follow the [standalone numeric control guide](../numeric-control.md) for current commands or the [Surface quick start](../../surface/README.md) for the language built on Core.
> This chapter describes the 0.2.0 milestone and the work proposed at that time. The [original verification report](https://github.com/vive-code-lang/vive/blob/da0c48525601165a5de2fdd453c483fd8bd21f30/docs/vive/results/domain-frontend.json) records its measurements.

Vive 0.2.0-research implements source-level numeric domains, local inference and monomorphic private helper inference. It compiles these programs through the existing C/Clang bridge to Linux shared libraries and bare Wasm. It remains a research frontend, with a signed 64-bit numeric transport. Automatic narrow storage, rank-1 polymorphism, full effects/resources and a production compiler are still future work.

## Try a program with inferred locals and helpers

```text
domain Count = 0..10000;
domain Total = 0..333283335000;

fn square(value) {
    return value * value;
}

pub fn kernel(n: Count) -> Total {
    var i = 0;
    var total = 0;
    while i < n {
        total = total + square(Total(i));
        i = i + 1;
    }
    return total;
}
```

```sh
./vive numeric check examples/domains/kernel.vive
./vive numeric api examples/domains/kernel.vive
./vive numeric run examples/domains/kernel.vive --input 10
./vive numeric build examples/domains/kernel.vive --target wasm
./vive verify
```

The result for input 10 is 285. The checker infers `i: Count`, `total: Total`, and `square(Total) -> Total`. `Total(i)` is an explicit conversion between distinct value domains. Declarations describe legal values once; the loop body does not repeat machine-width annotations. The [API output](data/domain-kernel-api.json) records the actual inferred contracts.

## Implemented grammar extension

```ebnf
domain-decl = "domain", IDENT, "=", signed-int, "..", signed-int, ";" ;
signed-int = [ "-" ], INT ;
```

Declare domains after the optional module declaration and before functions. Bounds are inclusive, nonempty and contained within the current signed 64-bit transport. Public functions require explicit parameter and result contracts. In a file declaring domains, private parameter annotations and result annotations may be omitted; constraint inference resolves them from calls and uses. Existing explicitly typed arithmetic programs remain a control.

This milestone is monomorphic: a private function has one inferred contract, rather than a generic version for every caller. Calls requiring incompatible domains produce a diagnostic. An unused unconstrained helper or value also needs an annotation. Explicit constructors supply a sole missing numeric context after all calls have been checked; known source domains remain distinct and conflicting conversion contexts require an annotation. The portable fallback-versus-diagnostic decision remains open for the held-out agent pilot.

## Numeric behavior

Ordinary arithmetic runs in the resolved numeric domain. Inputs, conversions, local bindings, assignments, operation results and returns retain range checks. Invalid values trap in generated code on every profile; the CLI rejects an out-of-domain `run` input before entering native code. Boolean values cannot become numbers by conversion.

Arithmetic preserves intermediate failures. In a domain -7 through 7, `(n + 7) - 7` traps when the intermediate addition exceeds 7, even if the final mathematical value would fit. The optimizer cannot cancel that failure. Division truncates toward zero; remainder follows `a - trunc(a/b)*b`. Zero division and signed-minimum division are checked by the existing arithmetic transport.

Direct literal operands such as `n + 1` and `n < 100` may sit outside the value domain: they are operation/bound constants rather than separately stored domain values. The operation result still checks its resolved domain. A constant assigned, returned or passed as a domain value must fit it; for example, `let x: Channel = 300` fails for a channel range 0 through 255. There is no general relational range proof or implicit cross-domain conversion.

`wrapping_add` is available only with the full signed 64-bit transport domain in this milestone. The [counter example](data/domain-counter.vive) uses an explicit `Counter` contract. Narrow-domain modular arithmetic is rejected until its own policy is specified. No implicit multiprecision runtime or allocator is linked.

## Closed interfaces and compilation work

`./vive api FILE` emits inferred function/local contracts and a canonical public-interface fingerprint. Public domain changes alter the fingerprint. Private body edits, unused private domains and declaration ordering do not alter it when the public contract is unchanged. This is a tested interface primitive, not an implemented incremental cache.

The checker uses union-find constraints with a 50,000-variable budget. No solver, whole-program search or runtime type tags are required. Public boundary contracts stop inference from depending on an unknown caller. Token byte offsets now advance with the lexer instead of repeatedly encoding the entire source prefix. Cold compiler timing and an agent token study have not yet been measured for this milestone.

Only declared public functions are default exports in domain programs. Synthesized guard helpers remain private; explicit export selection is still available. The `bl_fn_` numeric calling convention remains the existing internal fixture ABI. Values use the current numeric transport even when a semantic interval could fit fewer bits. Such a range is not itself evidence of a smaller machine layout or deployment.

## Verification that ran

The [raw domain frontend report](results/domain-frontend.json) records 3,774 valid native results, 48 sampled native trap checks and 4,647 Wasm cases across dev/size/speed. The independent oracle enumerates bounded add/subtract/multiply/divide/remainder cases and checks the complete channel range, counter edge pairs, explicit narrowing, invalid ABI inputs, intermediate failures and short circuit. Eleven frontend tests also cover compile-fail cases, inference, deterministic interfaces, recursion constraints and UTF-8 byte offsets.

The bounded kernel measured 1,792 native file bytes and 210 Wasm bytes in the size profile. It has a different accepted input contract and export set from the previous 1,848/243-byte arithmetic control. These are separate artifacts, not an apples-to-apples size reduction claim or a DefraDB deployment result.

## What follows

Close remaining integer contract edge cases and build a checked typed IR rather than expanding C-bridge special cases indefinitely. Compare bounded inference with explicit-width and exact-integer controls in the authoring pilot. Then evaluate representation-aware storage and shared bodies with matched interfaces. Resources, effects, record/union checking and a Rust frontend remain planned work. See [the first-principles gates](17-first-principles.md) and [the roadmap](13-roadmap.md).
