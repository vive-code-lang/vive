# Owner/count complete-source cost protocol

Selected development diagnostic. The unchanged two-export Surface module and
handwritten Core now pass the separate [complete behavior and negative gates](../../../docs/research/results/surface-count-resource/cost-summary.json).
Whole-file source accounting remains unrun. `binding.json` identifies the
preserved semantic inputs; the historical protocol at `5547f9ec7` remains the
frozen semantic sidecar. This is a diagnostic, not a language feature or
matched-guarantee/whole-agent acceptance result.

## Select the task before authoring or counting

The selected primary scope is the **unchanged two-export module**. Start
with `legacy/candidate.vive` at
`7a9aa1b858579e54110695b1252e3bf868365551`, the exact retained Reader provider,
and all twenty original literal histories: sixteen call `run`, four call
`early`. Count the entire actual Source module, including its unused `closed`
helper, both exports, domains, prototypes and private helpers. The handwritten
Core file must implement both public entries and may share private helpers.
It need not manufacture an unused analogue of `closed`. Its unused bytes remain
an explicit property of the frozen actual Source, not a claim of optimality.
A stronger separately qualified Surface expression remains eligible, just as a
stronger Core control does; the historical fixture is not a syntax optimum.

A **new, symmetrically selected run-only task** remains deferred. Author and freeze a new Source file removing only `early` and `closed`,
and a direct Core file exporting only `run`; retain Source `ready`, `scan`,
`join` and their declarations. The Core author may factor or fuse its private
implementation naturally. Qualify the new files on the sixteen original run
histories plus separately frozen boundary controls. Do not label that task the
twenty-history comparison. Do not drop an exported behavior only from Core, count a substring of the
old Source, reuse an old admission as new admission, or compare a pruned root
against unpruned companions without disclosing the difference. This secondary
task must be selected before its sources or counts are inspected for a win.

Neither diagnostic is a held-out authoring study. These source, provider and
case definitions are already public development material.

## Compact Core authoring strategy

Use ordinary Core, not generated Core, copied debug slots, unrolled loops,
assembly or a provider that computes the policy. Import the unchanged Reader
provider once; use its opaque `Reader` and three ordinary wrapper procedures.
Its raw handles remain private to that module. Keep only `run` and `early`
public in the authored client; mark every new helper private. Verify privacy
with a separate importing client rather than assuming export reachability
implies source privacy. The shared provider's existing public wrappers are the
same on both sides.

Core already supplies `val` words, vacant outputs, named locals, `set`, unsigned
`eq/lt/le`, `add`, jumps, calls with two successors and private procedures.
Use a small loop counter, total, work-error discriminator and payload locals;
reuse disposable word slots where their live/vacant states agree. The private
implementation can inline the always-true `ready` predicate while retaining
its mode-5 narrowing at the same selected iteration. It can fuse `scan` and
`join` into `run` or share a compact consuming finalization/composition helper
with `early`. Do not require the Source private call graph or copy each
generated parameter guard merely to enlarge Core. Conversely, no helper may
absorb the loop/decision algorithm into supposedly common setup.

Prefer late writes to the three public output slots. Core's existing
`stage results` is another legitimate option if admitted for this exact frame;
it is not required solely to inflate one treatment. Snapshot public scalar
inputs with `val` or demonstrably untouched ordinary formals. Any helper that
mutates a scalar needs a local snapshot or a deliberately matched write-back
contract. Loop body calls must retain the exact typed Reader. No caller may
unpack, copy, drop or replace it.

### Strong controls may use valid local invariants

Avoid imposing unreachable checks just to enlarge Core. With Count <=3 checked
at entry, an index starting at0 and incrementing by1 only below the captured
bound cannot exceed3. At most three guarded bytes <=63 are added, so total is
at most189 and fits Total <=255. A compact control may omit those two redundant
guards after independent review of these exact premises. This is a conditional
argument about this program, not a new Core range theorem or permission to omit
entry/read/close guards. Charge any required contract/proof explanation in its
appropriate source/context ledger.

Mode and value are immutable snapshots. The mode-5 Small check may run once at
the first positive iteration after acquisition if its observable ordering is
preserved. It must not move before acquisition or onto a zero-trip path, and
must not appear on the positive-limit early path. Keep the original physical
histories and additive boundaries; review optimizations without count feedback.
The generated-Source first-guard shape assertion does not prescribe the manual
control's labels or private call graph.

## Required behavior and interface

Public native ABI is three full unsigned 64-bit inputs followed by three fresh
word destinations, in declaration order. Success publishes
`[tag,primary,secondary]`; ordinary Source-modeled trap publishes `false`, no
words, `fault:null` in Reference, and leaves native `[91,92,93]` unchanged.
No input truncation, partial output publication or raw Fault substitution is
permitted. Bind exact checked entry/ok/err occupancy and typed emitted C ABI.

| Boundary or path | Obligation on the manual control |
| --- | --- |
| Entry | Guard Count <=3, Mode <=5, Byte <=63 before any provider operation, including zero trips and the otherwise-unused early mode. |
| Acquisition | Match ordinary open refusal, guard its Code <=63, publish Open(e); no Reader exists on refusal. Ignore the provider's unused success companion word just as the Source acquisition contract does. |
| Loop | Capture limit once, start index at0, test index < bound, execute mode-5 Small(value) only on selected iterations. Mode1/index0 continues through the latch. |
| Read | After either return, retain the same Reader and immediately guard Byte <=63 on success or Code <=63 on refusal before policy, copying or propagation. Err(0) is an error. |
| Policy | Mode2 applies Small(v) <=3; mode3/index1 breaks before adding v; otherwise add Total(v), then mode4/index1 returns the work result. A proven unreachable Total guard may be omitted under the invariant review below. |
| Latch | Advance by1; continue visits the latch and break/return bypass it. The entry/body invariants may justify omitting the unreachable Count guard; never omit the entry or payload checks needed by that argument. |
| Normal close | Close exactly once, consuming Reader on both ordinary exits. Guard Done ==0 on success and Code <=63 on refusal *after consumption*. A malformed close payload traps without a second close. |
| Composition | Ok(v)=[0,v,0], Read(e)=[1,e,0], Cleanup(c)=[2,c,0], Both(e,c)=[3,e,c], Open(e)=[4,e,0]. Preserve both independent error causes and zero inactive fields. |
| Live-owner modeled trap | Close exactly once; discard its ordinary success/error payload without a new range guard or recursive cleanup. Publish no ordinary Report. |
| `early` | A positive limit closes and returns Ok(0) without narrowing value. Zero limit retains ownership while Small(value) may trap; a valid value closes normally. Do not hoist Small(value) before the loop. |

Actual native observations must match exact open/read/close events, attempted
reads, successful acquisitions, consuming close attempts, physical finalizations,
per-read liveness, exact opened FILE identity and logical token1. Every acquired
modeled path finalizes once; open refusal and entry refusal finalize zero times.
The foreign adapter's ABI, `nounwind` and OS behavior remain trusted. A process
failure, timeout, true Core Fault or observer protocol abort is a failed stage,
not an alternative spelling of a modeled Source trap.

## Honest static-guarantee boundary

Both treatments must have real Core admission and opaque-resource custody:
the loop backedge cannot lose/duplicate Reader, and a consumed Reader cannot be
closed again. Preserve module privacy, public inputs/outputs, library access,
target grants and the same finite observable word protocol. This is not a
baseline allowed to assume honest in-domain provider words.

Core word types do **not** directly encode Source's nominal distinctions between
Count, Mode, Byte, Small, Total, Code and Done, immutable lexical loop indices,
or Source's whole-graph R1 profile exclusions. Runtime comparisons do not prove
that a hand-authored Core procedure statically rejects swapped equal-width
nominals. A language-neutral contract sidecar states the intended protocol; it
does not make Core typecheck that refinement. Surface API JSON and Core
declaration JSON are different disclosures, not identical APIs by byte equality.

Therefore call a successful result a **finite, fully guarded word-protocol
source diagnostic with matched checked resource custody**, with that static
guarantee delta published. It cannot establish the full matched-guarantee
minimum2x acceptance gate or general source-contract equivalence. If Root wants
that stronger task, first specify an executable equivalent nominal/refinement
boundary using existing Core facilities and qualify its real caller behavior;
charge necessary adapters to the side requiring them. Do not introduce dozens
of ceremonial wrapper types merely to make Core longer. A blanket claim of
equal nominal guarantees is a blocker, not a caveat to hide after counting.

## Qualification before the first count

1. Freeze selected scope, complete source files, semantic contract, literal
   histories, provider closure, native observer, Reference adapter and the
   intended accounting inventory. Preserve original20 bytes and source pins.
   Have an independent Core reviewer remove avoidable baseline verbosity and
   review the guard/custody map without token-count feedback.
2. Check the actual Surface file(s), full/selected APIs and emission maps in
   both inline/shared styles. Admit each actual emitted graph and the manual
   Core graph; capture exact declarations, input/exit masks, imports and
   provider grants. Manual Core has no fabricated Source emission or map.
3. Qualify the separate `cost-close-payload-v1` native/scripted adapters with
   direct raw-leaf probes before scoring the new boundary literals. They extend
   only the chosen close-success payload; the original observer/helper remain
   unchanged. Replay frozen literals through actual Reference and nativeC
   O0/O2/fatal ASan+UBSan. Reference substitutes only
   raw leaves and client import coordinates; verify every other provider/client
   byte. Recheck grants denied/accepted and exact typed C callable ABI. Never
   infer native file events from Reference words or expected observations.
4. Preserve first failures, exact argv/stdout/stderr/returncodes, tool/source
   revisions, declaration snapshots and retained source products. Seal the raw
   report with exact actor/fixture inventory before an accountant may consume
   it. New Source pruning requires fresh qualification, not a source-span
   shortcut. Retire only owned native products after the last consumer and
   retain bytes/identity receipts outside output directories.

Freeze additive, explicitly informed controls separately; do not call them
new preregistered independent holdouts. Proposed control obligations:

- Entry refusal before open: Count4, Mode6, Byte64 and full-word MAX64 plus
  existing 2^32/2^32+1 transport aliases where relevant. All outputs/sentinels
  unchanged and no provider events. The original20 alone do not cover these.
- Selected read error64, open error64, ordinary close success1, ordinary close
  error64, and a prior modeled trap followed by cleanup error64. Distinguish
  consume-then-trap from live-owner trap cleanup; close once in either case.
  Publish new literal rows for this exact legacy client; do not silently borrow
  the B-family rows, whose Source and endpoint policy differ.
- Admitted wrong-policy controls: add the second byte before mode3 break;
  stride2 on informed [2,0,0]; swap Both causes; map Err(0) to success; move the
  mode5 Small guard before zero-trip admission; omit a selected payload guard.
  Require actual admission and a successful wrong observation that the original
  literal oracle rejects. A syntax error does not test the behavior oracle.
- Custody/privacy refusals: drop/duplicate opaque Reader, close before a live
  backedge, close twice, unpack Reader from a client module, import a private
  policy helper. Expect static admission/privacy refusal for these mutations.
  Separately change a public exit mask to expose an output on refusal and
  require the typed declaration/ABI check to reject it before execution;
  preserve the actual before/after sentinel checks against renderer mistakes.
  Source nominal/index misuse remains
  a separately labeled stronger Source static check, not a demanded Core
  refusal that its word grammar cannot express.

## Ledger and feasibility screen

Report complete UTF-8 files independently, with comments and imports, on both
documented pinned model tokenizers; do not count characters or remove comments
only on one side. Publish three nested inventories, never a favorable substring:

| Inventory | Charge |
| --- | --- |
| Authored language closure | Complete Surface root(s) and actual task-specific declarations/adapters; complete handwritten Core root(s) and its actual task-specific adapters. Both pay the exact common Reader provider once. |
| Complete runnable fixture source | Above plus the common physical host/observer, required semantic/ABI contracts, and every adapter needed by the selected fixture. If Reference qualification adapters and oracle/driver sources are outside this runnable definition, list their exact full inventory and an all-qualification-source total separately; never omit them without disclosure. |
| Complete agent task | Actual teaching/context retrieval, tool envelopes/replies, authoring, repairs, qualification requests and all attempts, including failures/timeouts. Record source and actual tool-output pins. Context structured/source/auto are the existing tools; different disclosure detail is not a matched-information saving. |

Let common counted setup be B, Surface-only setup Bs, Core-only setup Bc, and
one client's full authored costs S,C. Cold source2x requires
`2(B + Bs + S) <= B + Bc + C`, equivalently
`C - 2S >= B + 2Bs - Bc`. Do not put only shared declarations in B while
hiding the host or contracts in an uncharged footnote.

For a declared n-client reuse workload with fixed setups, the condition is
`n(C - 2S) >= B + 2Bs - Bc`; for distinct clients use
`sum(C_i - 2S_i) >= B + 2Bs - Bc`. Equal setups reduce to the documented
`n(C - 2S) >= B`. Under equal setups with B>0 and C<=2S, repetition of otherwise unchanged
clients cannot reach the gate. A fixed-Core empty-Surface ceiling may diagnose
setup dominance, but is not an achievable result or reason to inflate Core.
Changed setup needs a new ledger and qualification. Repeating one task is not
a new corpus. No count or2x forecast is made here.

Only a later preregistered multi-task, matched-guarantee and failure-inclusive
study can assess the minimum source/whole-agent gate; qualified source size
does not imply faster compile time, runtime or a smaller deployment.

## Selected next actions

1. Keep the original two exports and all twenty histories as the primary scope;
   defer run-only pruning. Retain the explicit static-guarantee delta above.
2. Fix complete client/common/host/contract/adapter inventories and additive
   informed boundary literals before executing a new control. Existing while
   Source may be a separately declared syntax ablation, never the direct-Core
   baseline. Do not manufacture extra helpers or guards to lengthen Core.
3. The independently reviewed compact ordinary Core passes its first actual
   admission and declaration snapshot at `0f0169443`. Qualify the adapters, then
   actual behavior, caller refusals and custody before counting. Preserve the
   first admission receipt and the unmodified candidate.
4. Publish every failed attempt and the complete cost ledger. Any stronger
   matched-static-guarantee or held-out whole-agent study remains separate.

Use small Conventional Commits. Raw execution evidence belongs in immutable
private release assets, while Source, controls, manual expectations and compact
findings remain in Git. No result or minimum2x forecast is made by this plan.
