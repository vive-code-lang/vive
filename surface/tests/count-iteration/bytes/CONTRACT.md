# Proposed standalone owner-free count/Bytes intersection

Source review and independent manual cases only; unrun and unadopted. No shared
edits, imports, targets, Git, network or model calls. Root owns implementation,
paired-spec review, exact source pins and qualification. Preserve the existing
record-filter `while` source, independent Core and all their receipts unchanged.

## Narrow admission, existing semantics

Permit normal Source `for i in 0..endpoint` in **one standalone owner-free
module** containing the existing explicit incoming read-only Bytes signatures
and acyclic helpers. One root per function, not one root total for the module:
the caller and its helper each name their own incoming view. No imports, resource
declarations, Words, host roots, projection groups, operation units, failure
scopes, multiple/mutable roots, view locals, stored/returned views or new grammar.
Here imports mean Source imports and host roots mean the separate HostType
profile; an already admitted Core provider's complete dependency closure remains
checked and freshness-bound normally. Do not introduce generic iteration,
lifetime inference, a default domain or ABI.

The exact current gate is `surface/compiler/count_iteration.py:preflight`:
`_carrier` combines builtin Bytes/Words and rejects them with S_VIEW before the
owner-free `return False`. `_annotations` includes every function's annotations,
return, declared sums and typed bindings, including unused functions. The
module-graph call in `surface/compiler/modules.py:174` runs before projection or
special-profile expansion; the direct call in `checking.py:69` must agree.

Proposed local change, in order:

1. Keep the no-count fast path and existing CONTROL S_UNSUPPORTED, owner-free
   scope-marker S_SCOPE and pending/operation S_OPERATION precedence unchanged.
2. Distinguish lexical builtin Bytes from Words using each Group's `declared`
   set; keep Words S_VIEW everywhere. A nominal domain named Bytes/Words does
   not select this intersection. Do not globalize spelling resolution.
3. If any builtin Bytes occurs, require exactly one Group, complete original
   `public`/`imports`/`projections` authority, empty imports/projections, no
   resources and no nested HostType anywhere. Missing authority, including the
   legacy four-tuple form, cannot grant this new composition: refuse S_VIEW.
4. Admit builtin Bytes only in incoming parameter annotations. Keep Bytes in
   results, nested outcome/sum payloads and typed local bindings S_VIEW. Then
   leave normal byte validation responsible for explicit view access, one root,
   exact root identity and all expression/storage/escape restrictions. No
   duplicated general byte checker is needed.
5. Return **False**, as for other owner-free count groups. The preflight result
   means `count_resource_profile`, not general count admission; setting it true
   would accidentally select resource-specific paths.

Do not narrow the scan to reachable functions or to functions containing a loop.
A standalone unused byte helper now can be valid, but an unused forbidden type,
second root, import, host/projection or resource still cannot be erased. Retain
ordinary scalar/host count admission when there is **no** builtin Bytes, and
preserve the owner/count family's separate existing checks.

## Why the existing emitter is plausible, not yet qualified

`byte_calls.argument` requires an exact incoming root; `actual` snapshots first
then last, retains their ordinary guards, checks ordering and parent extent,
and only then forms a Core call-local window. `shared.ProcedureEmitter.call`
uses that path and inherits `lowering.Emitter`'s for branch. That branch captures
the endpoint before index scope, preserves a distinct immutable index, uses a
dedicated continue latch and restores the outer trap path. Keep all of it.
Neither a count bound nor an immutable index proves the byte window exists;
retain every position arithmetic, extent and selected-payload guard.

Both requested helper-window routes already use real Core procedures. They are
not independent lowering algorithms. Verify the root remains live across the
header/latch, nested windows, break and ordinary helper refusal; zero-trip must
still check the body. No borrow-root local or additional host capability may be
introduced to make emission succeed. Any needed ABI, module or lifetime redesign
is a stop condition for this small proposal; keep the while client useful.

## Discriminating qualification and preservation

[cases.json](cases.json) provides tiny manual source/use witnesses, forbidden neighbors,
raw Group-authority controls and an exact proposed record-client loop edit.
Reused B01–B16 answers remain the frozen `369ba76b7` record-filter oracle;
they are reused development histories, not new independent holdouts. Pin the
later actual while `program.vive` separately: it was not part of that initial
contract-only freeze. Apply the four exact edits to that pinned source and
require full/selected APIs, provider interface and three-word Summary ABI equal.

Only `builtin-Bytes-unused-helper` in the original count rejection packet is
deliberately migrated to checked. Add an explicit adoption map, retaining its
historical S_VIEW and all historical receipts. The imported Bytes refusal,
Words controls and cross-module lexical-shadow refusal stay S_VIEW. Existing
synthetic count-unit tests for nested return/bind carriers remain refusals;
new parsed positive controls must carry real authority, not a weakened mock.

First freeze cases; implement a local preflight change with focused normal/-O
source tests and no-loop/old-profile regressions. Then run normal CLI check/API,
both export options, actual generated Core/declarations and fresh Reference/native
O0/O2/fatal-sanitizer record histories using the approved three-output observer.
Keep causal B04 raw-leaf calibration, B12/B13 trap/refusal split and B16 Reference
Fault anchor; native still checks only false/no-publication for Fault. Reuse the
qualified while/direct-Core work, rather than regenerate its answers or build a
new framework. Inspect maps/artifacts for the actual windows and loop snapshot.
Required ordinary context/editor/profile freshness checks remain Source claims,
not captured-worker facts or new public authority.

Paired review: amend S-ITER-001's blanket builtin Bytes/Words exclusion and add the
narrow intersection to S-LIBRARY-003. S-ITER-002 owner restrictions stay intact.
Review Core VC-005 and record that existing bytes/word/call/branch/guard contracts
and host ABI suffice; no Core implementation or source-lock refresh is justified
solely by this Source change. Update `docs/spec/compatibility.json`'s count scope,
paired HTML and relevant conformance/STATE entries when Root adopts it.

The useful algorithm is record validation/filtering, already possible with while.
This candidate removes manual index/latch maintenance and guarantees captured
counts; it does not unlock a new algorithm. Compare complete, equally factored
Source/Core clients, all helpers/provider/tool/repair costs and retained failures.
Preserve negative source-floor findings and S1–S7 obligations. No 2× whole-agent,
compile/deployment improvement, static Core nominal parity or native theorem is
inferred. A later coherent promotion could use
`feat(surface): compose count loops with read-only byte roots`.
