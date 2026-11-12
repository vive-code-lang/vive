# Eager numeric bitwise operators

Selected next slice after the contextual operation-constant correction. Admit
binary &,|,^ only; shifts and complement remain deferred. No implementation or
new qualification is included in this contract. Existing Core and/or/xor suffice;
no Core/ABI/wire/default/representation/count/capacity change is selected.

## Values and evaluation

Use ordinary named nonnegative domains and existing operation-literal rules.
Unify runtime operand contracts nominally; result retains that domain. Bool,
views, records and distinct nominal domains remain errors. No truthiness or
numeric default is introduced. All physical operands fit0..U, so bitwise results
fit that transport without a carry/high-product check; apply the ordinary
selected-result lower/upper domain guard. Do not silently narrow or mask a result.
Operation constants may exceed their contextual domain and must retain their
actual values; they do not become independently stored/passed domain values.

Evaluate both operands once, left-to-right, preserving existing guards/effects.
Numeric bitwise is eager:0 & rhs and U | rhs still evaluate rhs and preserve its
traps. Logical &&/|| remain Bool-only and short-circuit. Constant-fold only under
the existing both-constant policy, then enforce the selected Source domain.
Preserve intermediate failures even when later bits would cancel them. In a
domain0..10, (8^4)^4 must fail at intermediate12 rather than recover8. An unused
physical value is not permission to remove earlier Source work or failure.
Existing trap/capture/owner cleanup and output publication remain in force.

## Precedence and spelling

Keep longest lexer tokens &&/|| before solitary &/|; preserve comments, existing
hex/decimal/underscore integer syntax and all old relative precedence. Strongest
to weakest binary tiers are:

1. * / %
2. + -
3. &
4. ^
5. |
6. ..
7. < <= > >=
8. == !=
9. &&
10. ||

The bitwise operators associate left. Thus value & mask ==0 compares the masked
value; arithmetic binds before masks, masks before ranges/comparisons. Existing
comparison/range chaining restrictions remain. Bitwise on Bool rejects S_TYPE;
use &&/|| for logical conditions. Shifts require separate count typing, behavior
at>=64 and lost-bit policy, not accidental Core modulo64 semantics.

## Independent gate

Freeze manual masks/values and authored Core before code. Cover full-word edges,
hex/underscore forms, non-power-of-two upper bounds, nonzero minima, outside-
context operation constants (valid AND identity versus invalid OR result), and
intermediate XOR/AND failure before cancellation. Cover eager absorbing masks,
logical short-circuit preservation, precedence with arithmetic/comparisons and
inference/type/constant refusals. Original host callbacks should discriminate
left/right/once and traps with existing captures. Run Source/Core/Reference/native
O0/O3 through both lowerers; preserve old no-bit Core/API bytes and exact JSON.
Retain first failures and independent answers. No native theorem, new scalar
linearity/storage rule, performance/deployment win or whole-agent2× claim follows.
