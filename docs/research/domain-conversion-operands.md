# Numeric conversion operands and agent feedback

This is a recorded usability finding and a future test lead. No syntax,
inference, numeric, tool-protocol or default-format change is selected.

With `Count=0..2`, `Byte=0..255` and `i:Count`, `Byte(17+i)` performs Count
arithmetic before converting its result. The emitted addition can therefore
refuse before the Byte conversion. This follows the current intermediate-check
and nominal-domain rules; it does not establish a missing context-propagation
bug. [Numeric rules](../../surface/spec/SPEC.md#s-numeric-001)

The [elaborator](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Elaboration/Expressions.lean) checks a
conversion operand without replacing a known source domain. Binary unification
anchors the fresh literal to the known operand; [defaulting](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Elaboration.lean)
only fills unresolved types. A typed destination unifies rather than implicitly
converts a Count operand. [Lowering](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Lowering/Numeric.lean)
preserves the earlier operation guard before the later conversion.

During phase qualification, the original limits0/1/2 produced success0, trap,
trap. Nine separate diagnostic commands at tools050564 established the cause.
The additive explicit-operand recipe `Byte(17)+Byte(i)` then produced totals0/1/2;
the intended later argument trap remained a trap. The frozen source, provider,
actor and result literals are preserved. [Correction and verified evidence](results/iteration-local-phases-linux-20261117.json)

The existing shorter form `17+Byte(i)` is now independently qualified in the
[nine-case packet](../../surface/tests/numeric/conversion-operands/CONTRACT.md).
At `0cd70609b`, tools `8a2ed37a6` pass49 commands,18 Reference and36 native
observations: short and explicit forms produce17/18/19 for i0/1/2; the original
Count-intermediate form traps at all three inputs. Both call modes and GCC O0/O2
preserve full words, false sentinels and canaries. Four executables were retired
(65536 allocated bytes). [Verified evidence](results/conversion-operands-linux-20261117.json)
retains exact source/tool pins. Keep the delivered phase recipe intact.

This is existing behavior, not new inference or a complete numeric-policy gate.
Future policy work must compare limit errors, high-byte overflow, differing nominal domains,
constant-only expressions, casts after intermediates and effect/guard order.
Use equally factored Core controls before claiming agent/task token gains.

Existing machine inspection with `observations=true` exposes resolved expression
types and sites through the [interface](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Driver/Interface.lean).
Start with explaining that evidence rather than adding a new mandatory query.
An always-impossible-range advisory would need a sound lower-bound argument;
current arithmetic lowering mainly propagates upper bounds. Hard rejection
would alter intentionally modeled traps and potentially earlier effects. Treat
that as a separate compatibility decision, not a repair to this resource fixture.
