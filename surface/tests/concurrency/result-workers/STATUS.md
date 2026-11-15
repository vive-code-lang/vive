# Scalar-payload Result task workers

Fixed runtime `2cc34366f`, eight-context packet `10679ebab`.
Both modes pass 16 Reference and 36 total native observations: 32 original and
four separate EAGAIN controls, across pointer/generated-value forms.
Application Err0/Err1 remain ordinary worker values. Parent policy yields
15/105/230/115/231/301; application Err0 gives outer Ok105 or Ok230,
distinct from actual launch Err0/outer true[1,0]. Child and postjoin guard traps
stay outer false after joined settlement; output publication matches.
The pthread actor observes attempts/starts/entry/return/join, not independent
foreground/application-arm counts or a general task transport theorem.
All 52 commands, runner and supervisor exit 0. Final Source 32 normal/-O pass;
initial normal 32 predates the small match-contract guard and is separate.
295 inputs/seven tools/162 imports stay stable; six ELF/114688 allocated retired.
Earlier full 61a passed 2773/517.840s test 0/completion-record 0 at stable HEAD;
it predates both prelude and Result workers, with no fresh full-suite claim.
[Qualification](QUALIFIED.json) records limits; raw retention is pending.
No owning outcomes, wider task graph, token/performance gain or native proof claim.

## Mixed-width workers

At `c5db75ebd`, [two mixed-width entries](mixed/source.vive) passed the
[shared Linux receiver](../scalar-pair/replay/README.md) under Clang 18 and
GCC 13. Each compiler ran 24 Reference observations and 56 native calls
across inline/shared lowering and C pointer and struct-returning interfaces.
The [case table](mixed/cases.json) contains six input histories for each orientation.
With the scalar in the foreground, success yields `Ok(82)`. Application
`Err(0)` and `Err(1)` yield `Ok(170)` and `Ok(171)`. Reversing the widths
yields `Ok(127)`, `Ok(207)` and `Ok(217)`. Each orientation
also traps in either worker or after the join. All admitted cases completed a
real child enter/return and join. Each compiler's eight real EAGAIN controls
returned outer `Err(0)` with zero child events. These cases are independent of
the original both-Result packet above.
