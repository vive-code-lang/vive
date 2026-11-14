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

Next: qualify #424 implemented opt-in compact linker layout; 20 focused tests
pass normal/-O. Controls frozen at
`82015fcd6`. CLI/native-library delegate owns production/tests; Root owns specs
and integration. Default recipe remains unchanged.
D174/C185 paired specs and historical Core interface lock remain unchanged.
Local atlas http://localhost:8791 serves D174; static site checks pass;
port 8787 belongs to another project. No owned Rust outputs; preserve shared
active Core `.lake`. Credentials/configuration remain private under `.local/`.
