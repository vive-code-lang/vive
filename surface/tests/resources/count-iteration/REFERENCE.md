# Scripted Reference input adapter

`reference.py` substitutes only the provider's three raw foreign declarations
with private Core procedures. It preserves every other byte, including nominal
resource declarations, wrapper bodies and imports. Reader uses `vloop_*`; M1
substitutes its `vexit_*` declaring dependency while retaining the importing
`owned/library.vive` wrapper. These inputs are separate from the native observer's
real files and token identity.

The adapter accepts exactly the seven explicit provider controls in the frozen
rows. M1 has no provider actions; its receiver must supply an explicit inert
configuration. Unknown controls, Boolean/integer confusion, more than three
bytes or a refused-read index beyond six fail before construction. Error payloads
remain full words so invalid Source-domain values still reach existing guards.

The private state is `attempt * 4 + cursor`, starting at zero. Every read advances
the attempt. Successful reads advance the cursor; injected refusal and EOF leave
it unchanged. The finite tape admits six reads and all seven reachable prefixes
at close. An impossible prefix, native token one or seventh read reaches Core
`fault`. Close consumes on both ordinary outcomes. This state is a scripted read
position, never a physical file identity or allocation observation.

`reference-controls.json` and its hand-authored Core appendix distinguish a
retry yielding `[11,7,22,33]` from invalid-state and seventh-read faults. Their
limited development probe passes actual Core admission and three Reference calls.
The first probe's empty-exit-mask syntax mistake and explicit correction are
retained separately. That private development result does not qualify a later
committed receiver or any generated Surface client.

Pure construction tests cover literal transition tables, strict input bounds,
declaration identity and exact restoration of every non-leaf byte. They run
normally and under optimized Python:

```sh
python3 -m unittest surface.tests.component.test_count_resource_reference \
  surface.tests.component.test_count_resource_contract
python3 -O -m unittest surface.tests.component.test_count_resource_reference \
  surface.tests.component.test_count_resource_contract
```

The full receiver must admit each transformed provider and each projected client
before execution. Its import-only projection must preserve every other byte of
the freshly Source-emitted Core product and its actual ABI. The existing
`surface/tests/results/Reference.lean` uses `runHostObserved`, preserving a
non-null Fault separately from ordinary `false/[]/null`. Its default fuel is
100,000 instructions. A missing stage, fault, fuel error, crash or timeout fails
the corresponding frozen client history; none may be recast as a Source trap.

The adapter computes provider inputs only. It does not choose expected client
Reports, arithmetic results, cleanup policy, API or traps. Scripted observations
contain no fabricated native liveness, event or close counters. Finite agreement
does not prove arbitrary-loop behavior, OS cleanup or native refinement. The
75 frozen client histories and all broader resource profiles, including SSH,
retain their independent acceptance obligations.
