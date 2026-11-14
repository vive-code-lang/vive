# Vive handover

Active on `main`; continue autonomously. Read [Surface state](surface/STATE.md),
[plan](surface/PLAN.md), [progress](surface/PROGRESS.json) and local instructions.
Use small Conventional Commits and independent behavior/full-flow checks.

Current implementation: `d0a140338` (#423), invocation-local inference indices.
Frozen `3111065e4` probes keep exact contracts/API/Core/maps and three rounds,
while record-map construction falls from six to one. Targeted 56 tests pass
normal/-O; finite native follow-up passes at `f362e4fe4` (4 Reference/8 value, 34 commands
exit 0); first preflight failure is separate and 42-member raw retention verified. This is not a timing/memory claim.
Jeff has the inference handoff and owns broader scaling changes in inference.py,
shared.py and call_planning.py. Coordinate overlaps; Root integrates our work.

#422 copyable signed count loops are qualified at `eb9cc3765` and verified
95-member retained. The separate detached component suite passed 2,004 tests,
exit 0; the earlier interrupted attempt is preserved separately. No active guard
or source hold. Earlier delivered slices are linked from Surface state/history.

#424 bounded compact layout passes at `8a31168be`: 16 bundles/28 reused calls,
190 commands/runner/supervisor exit 0; complete bundles save 8,709–8,789 bytes.
First preflight failure is separate; platform license text and full deployment
costs remain open. Verified 289-member raw retention is committed. No active guard.
Next: freeze #425 pure record-bearing outcome producer packet, then implement
without changing Core transport or Jeff's shared-emitter scope.
D174/C185 paired specs and historical Core interface lock remain unchanged.
Local atlas http://localhost:8791 serves D174; static site checks pass;
port 8787 belongs to another project. No owned Rust outputs; preserve shared
active Core `.lake`. Credentials/configuration remain private under `.local/`.
