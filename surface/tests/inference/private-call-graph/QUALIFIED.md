# Local private-call type inference

Private word-input types can propagate through an acyclic local helper chain.
Explicit caller/header contracts anchor one solver cell per exact declaration
and formal; direct private calls connect those cells. The frontend applies the
same solved overlay to both header passes without rewriting source. Ordinary
Core admission still checks modes, readonly effects and both exits.

The [frozen contract](CONTRACT.md) retains the existing EBML leaf body and eight
literal histories. Two relays route the same four physical observers through
`width_route → width_step → ebml_width`. The inferred version omits twelve
private word annotations. The explicit and `places: word` controls keep identical
bodies, calls and exit behavior; a declared default remains a distinct control.

## Source and runtime checks

Packet: `ecefa8fe3e94c195aaf714885f30b4af1b5ab0ea`.
Implementation and compiled tools: `99d3ae6a17ac3dc9bdac06350587830e8b5e3f84`.
The baseline at the packet revision with tools `68d06c8a2` meets eight expected
statuses: six prerequisite/control admissions exit 0, both inferred routes exit
1/S_UNSUPPORTED at the authored-call restriction.

All five tools build with exit 0 in 75.679958 seconds. The focused run exits 0:
91 methods, 11.970 unittest / 12.252418 supervised seconds. It includes public
interface equality, exact annotation-only source changes, typed intermediate
anchors with and without physical callers, all refusal prerequisites, cycles,
missing/conflicting anchors and the earlier resource/match regressions.

| Lane | Commands | Reference observations | Native observations | Retired ELFs |
| --- | --- | --- | --- | --- |
| Explicit types | 6, all exit 0 | 24 | 48 | 2 |
| Declared default | 6, all exit 0 | 24 | 48 | 2 |
| Inferred types | 6, all exit 0 | 24 | 48 | 2 |

These repeat the same eight recipes across three accessors and native O0/O2;
72 Reference and 144 native observations are not 216 independent histories.
The accessors always succeed and separately publish helper status, marker and
width. Helper refusal therefore appears in the status word and full partial-write
values. This does not qualify a direct native helper-refusal ABI or host input
memory. Each lane requires actual Core and separate package admission; its native
exports are compiled separately from the package-admission test.

At each optimization level the complete ELFs are byte-identical across the
three lanes: O0 15,464 bytes, SHA-256
`b44b79769700a868391a141f3a54e19eef9ea4e091194e585837ce328cc551ab`;
O2 14,952 bytes, SHA-256
`9c8f3e6339e22a53947db7be7c2a5c8b6dc64c75b3e47c29eb60a4cfcf6b397a`.
This is finite artifact identity, not a runtime-speed, smaller-binary or complete
deployment result. Six ELFs retire 91,248 logical / 98,304 allocated bytes;
three package-admission caches retire another 565,248 allocated bytes. All paths
are checked absent after their final consumers.

## Cache and integration

The [literal cache mutations](MUTATIONS.json) match all eleven expected statuses:
`0,0,1,0,1,0,1,0,1,0,0`. Removing physical anchors, conflicting caller types,
contradictory typed intermediates and readonly body writes refuse; exact restores
and warm reuse admit. These are seven admissions/four semantic refusals, not
runtime histories. The owned cache is retired after its final consumer.

Existing logical-call, frame/generic/loan and package integration scripts exit 0
in 3.828202, 2.074206 and 12.557071 seconds respectively. These checks retain
their own finite coverage; no broader native theorem follows.

The initial full stops after four methods on a test's missing old scratch parent.
A test-only fix at `4f517bec2` passes twelve targeted methods. The second full
stops after 31 methods on the same assumption in another synthetic runner.
Setup fix `f456bc5b3` creates only non-secret synthetic scratch, preserving output
location guards; eight prerequisite cases pass separately. A two-module attempt
hits its 120-second budget during the heavy complete-journal fixture and has no
normal test completion. Original failed/incomplete receipts remain separate.
The final full at `f456bc5b3` with tools `99d3ae6a1` passes 2,964 methods:
actual test/supervisor exits 0, no failures/errors/skips, 659.158 unittest /
664.603387 supervised seconds. Its 8,892 durable events contain exactly one
start/success/stop per method. No Cargo target was created.

Preparation-only checks run no compiler/target: an initial driver passes an
unsupported --lake option to the cache receiver (exit 2); the corrected six checks
exit 0/status prepared. The delegate's first AST-comparison script fails before
its corrected static check. A Root inspection initially miscounts retired entries
as all ELFs; reports also include package caches. The corrected inspection
classifies them separately without changing any run result.

## Boundary and retention

Only local monomorphic direct private call statements participate. Each logical
actual is an authored formal, with existing mode markers checked normally.
Participating new-edge formals are missing or exactly word-typed; non-word/owning
frames require their fully annotated path. No new public, imported, foreign,
generic, owner, mode, result, exit or body-derived default inference is granted.
Unrelated typed declarations and no-hole files retain ordinary parsing.

Adjacency reachability/cycle worklists are O(V + E) after lexical edge discovery.
The existing solver resolves exact constraints; this is not a measured compiler
speed claim or formal resolution proof. Minimum 2x whole-agent cost, full-corpus
source efficiency, broader inference, native refinement and database parity
remain open. Combined evidence preserves each phase and its exact source/tool pins;
publication verification is recorded in the linked summary.

A separate lazy-collection refactor at `35157a9c4` restores the old typed/default
header work path, collecting typed relay anchors only when holes exist. Its build exits 0 (67.967732 seconds), 91 focused methods exit 0 (12.210 unittest
seconds), and the same three runtime lanes, eleven cache steps and three
integration checks pass. The full pass above remains at its original revision;
no full at the refactor is claimed.

Incoming Core demand-driven header/call inference is preserved at merge
`9289fd876`. Its all-five build exits 0 (177.332810 seconds), 91 focused methods
exit 0 (10.838 unittest seconds), and the same runtime/cache/integration matrix
passes again. Seven native-input parser checks and the unchanged consumer
regression also exit 0. These repeat the same recipes and do not create a fresh
full or performance comparison.

## Inspect and restore

```sh
core/.lake/build/bin/vive check core/spec/examples/private-call-graph.vive
python3 scripts/artifacts.py restore private-call-graph-linux-20261118 --from release
```

[Retained evidence](../../../../docs/research/results/private-call-graph-linux-20261118.json)
includes 446 raw captures and 335 selected Git objects. Private upload, fresh
download, every-member checks, standard isolated restore and optimized saved
inspection each exit 0. The nine-member asset SHA-256 is
`1404fc793994c68c59a36fe12589205f06514bc95b3e29e71552cac844caa25a`.

Original retention-only failures remain in the asset: source extraction first
mistakes unittest class/method selectors for module paths; an early saved reader
shadows its expected-value function; an unverified package points at the earlier
partial directory. The final tools correct these issues and pass the saved
inspection before publication. These are retention-tool outcomes, not failed
language/runtime tests; no incomplete archive was published.
