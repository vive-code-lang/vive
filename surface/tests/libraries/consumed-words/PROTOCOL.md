# A copied word can be consumed

Freeze this protocol and the three Core providers before changing Surface
binding admission. The existing [writeback client and 32 literal cases](../writeback/README.md)
remain unchanged. New providers consume the `rewrite` input on success, refusal,
or both; they preserve its original output values, including the deliberately
invalid payload. Their `pair` operation consumes its first input on success.
The original retaining provider remains the independent before/control arm.

Keep Core's existing `value_alias` explicit-`val` procedure as a separate control.
The four literal [boundary observations](val-cases.json) cover repeated caller
arguments, repeated literals and unsigned wraparound. Its private word copies
must remain correct; that existing Core rule is not the new ordinary-word bridge
rule and cannot substitute for the consuming fixtures.

Surface arguments remain values. A private, monomorphic, ordinary word-only
Core callee may consume its **distinct temporary input copy**, not the caller's
binding. The caller's nominal domain and value survive both ordinary outcomes.
Result payloads still come from unambiguous initially vacant result slots or
explicit singleton payloads; a consumed input is not silently reclassified as
an output. Input guards, result guards, left-to-right argument evaluation and
both-output trap sentinels remain mandatory.

This first extension is word-only. Opaque-owner acquisition/edit/take and
transition bindings retain their existing requirement that scalar inputs remain
present on both exits. Borrowed, scoped, generic, non-word and host-owned formals
remain refused. No capability or foreign permission is inferred from occupancy.
Keep those refusals independent; reusing a common word validator must not widen
the owner profiles accidentally.

## Before implementation

1. Admit all three Core providers with the actual checker and checked declaration
   query. Preserve each formal's exact entry/success/refusal occupancy.
2. Confirm the current Surface binder refuses the new providers specifically
   because an input can be absent on return, rather than because Core failed.
3. Run the unchanged retaining provider through all 32 literal observations,
   both inline/shared strategies, Reference and Clang/GCC O0/O2/sanitized native
   execution. Existing retained qualification remains historical, not a rerun.

## After implementation

Each provider must preserve the full unchanged 32-case oracle through both
strategies and both compilers: caller values on each exit, two arguments naming
the same caller binding, nested private helpers, input-domain traps, helper
arithmetic traps and an out-of-domain returned payload. Native refusal leaves
every output sentinel unchanged. Keep all raw observations and sanitizer logs.

Admit a deliberately wrong generated program that bypasses a scalar snapshot;
normalization of the consumed actual must then change the caller observation
and be detected. Aliasing the two actuals of `pair` must fail Core admission.
Remove a returned-payload guard in another admitted control; the independent
case must detect the invalid value. These test the emitted program, not merely
the binder's metadata checks. A refused or faulty control is not an admitted
wrong-code detection.

Review S-LIBRARY-001 and both paired specifications before activation. Core
already defines each ordinary exit's occupancy; no Core source or ABI change
is required. The extension permits more direct scalar adapters, but does not
establish a 2x token saving, generic vector binding, resource admission or a
native refinement theorem. Keep the previous vector/source losses visible.
