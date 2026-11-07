# Same-function scalar pattern / resource scope — independent contract

Expected sources and answers were authored without running a compiler, parser,
provider, Reference interpreter, native program or model. This packet is frozen
before implementation for issue #316. The current compiler still rejects this
same-function combination; the contract selects no production syntax default.
DECISIONS.md records Root's final pre-implementation placement/owner choices and
the separate additive shape/admission controls; it supersedes earlier proposals.

## Exact first admission slice

One marked acquisition and at most one ordinary scalar Result pattern in the
same root-defined function, directly in its authored list after the marker.
The acquisition is private, owner-free on refusal;
the sole ordinary resource has its explicit consuming finalizer. Pattern RHS is
an existing scalar Result helper/local or retained provider call, with numeric
domain/Bool payloads; its fallback terminates by function return. Selected names
enter the same authored lexical block, with earlier scope visible to RHS/else.
The selected continuation runs once and the RHS runs once. Preserve original
same-block duplicate/name rules even if implementation elaborates a nested match.

Keep/replace is explicit in every source. A failing ordinary exit settles this
specific live owner before publishing its selected cause. Successful returns
must discharge the owner normally. Consumed close has already ended custody
before any produced-payload guard can trap. Already-trapping cleanup does not
publish or validate an ordinary cleanup payload. Keep/replace still loses one
cause; it is not a Both/lossless mapper.

Owning/VariantCall patterns, loops in the newly mixed function, multiple
simultaneously live owners, pending/SSH children, instances/targets, Bytes/host inputs
and new imported mixed composition are outside this first slice. This does not
ban any previously admitted unmarked helper, ordinary match, count/scope/while
or linked-module profile elsewhere. Complete parsed-graph checking remains;
unused functions cannot be skipped. No new grammar, general products or ABI.

## Complete source and API controls

- sources/pattern/{keep,replace}.vive contains the direct candidate.
- sources/match/ contains an explicit ordinary match with its whole successful
  continuation inside Ok, and the same terminal fallback. This is an existing
  construct and not generated Source Core.
- sources/helper/ uses two separate retained edit-owner pattern helpers and
  ordinary caller propagation, following the already qualified #313 shape.
  Helpers must retain the original owner on ordinary exits; a helper trap must
  reach the caller's correct cleanup context. No provider algorithm is hidden
  in those helpers.
- provider.vive is byte-identical to frozen7a9 Reader, one-file/no imports:
  aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614. It implements the real ownership
  protocol, not the client algorithm. Its exact loaded declaration snapshot,
  nominal opacity and acquire/read/close custody masks must be freshly checked
  with Root's independently approved actual Core tools before Source admission.

api.json contains complete manually authored ordinary check/API literals, with
full and each selected public API, identical across treatments/policies. Full
standalone API includes private Done along with Byte/Code/Wide; selected APIs
close only their parameter/result domains. No resources/sums/hosts/context-facts
or public-admission flags are invented. Canonical companions are literal JSON
plus one LF; fingerprints mechanically hash compact recursively sorted JSON
WITHOUT that LF or fingerprint. Only sha256sum was used for this byte metadata;
no Source API was queried. Candidate/match have5 functions, helper has7.

The public entries have one Code/Wide input and ordinary Result[Byte,Code]
transport: Source Ok=[0,value], Err=[1,code]; both are Core-ok results. Preserve
style-aware Core valueInput (inline true; shared absent/false) and ordinary
entry/ok/err masks. Physical observation uses the existing typed Result2 bridge
to REPORT3; it does not redefine the Source callable as three outputs.

## Sixteen manual histories per policy

cases.json contains all32 policy answers, complete one-line Reference literals
and COMPLETE native JSON expectations: result words, original91/92/93 places,
events, every custody counter, physical liveness/FILE identity and native token.
It also fixes the exact seven raw provider controls and observer argument words.
The same literals apply independently to all three treatments.

S01–02 reject acquisition with Err0/7 (no read/close). S03 returns Ok7.
S04 maps readErr0 to workErr0; S06 intentionally maps readErr7 to workErr0, so
turning else into implicit propagation is incorrect. S07 keeps0 versus replaces9;
S08 keeps7 versus replaces0. S09–10 return the explicit closeErr0/9 after readOk.
S11–12 trap on produced Byte64/read-Code64 before the pattern can ignore it.
S13–14 trap on successful-close Done1 or closeErr64 AFTER consumption, without
closing twice. S15 traps on fallback-only Code(Wide64); S16 also supplies
cleanupErr64 while that trap is already pending, which must remain a trap.

S05 is the deliberately stronger pre-freeze refinement of the earlier NOTE:
fallback_trap(Wide64) with readOk7 must return Ok7; the fallback conversion must
not be hoisted/evaluated on success. This replaces the redundant proposed
readErr7→work7/closeOk row. Primary7 is still tested against cleanup0 in S08.
No frozen oracle or observed target answer was changed.

Read/close event spelling comes from the existing observer contract, not an
observed new run. A successful close has NO event payload, even when the5d
injector returns malformed success1: S13 correctly records close:ok. Acquired
histories observe the exact opened FILE for their one read and one close,
logical native token1 and zero liveness afterward. Refused opens have null close
liveness/token and no FILE identity checks. No Source/helper call counter is
fabricated. Reference uses scripted logical private state, not native FILEs.

Reference SourceTrap is false/words[]/fault:null; native false alone cannot
distinguish that from CoreFault. Actual Reference classification plus exact
modeled guard/cleanup behavior remains necessary. This packet supplies no new
provider CoreFault expectation or raw-provider completion theorem.

## Refusals, historical migration and budgets

refusals.json supplies ten complete refusal sources: eight source-defensible
codes and two newly Root-selected bounded-profile decisions. Nonterminal
else, selected-name use on fallback, duplicate selected local, unused missing
name and successful return with a live owner are causal new controls. Retained
owner loss, owning pattern and real VariantCall reuse exact earlier fixtures.
The latter requires the genuine VariantCall and complete actual seven-file
provider closure FIRST; missing/bad-provider S_LIBRARY cannot count.

R08/R09 are complete two-pattern/loop sources outside this bounded proposal.
Root selected S_SCOPE before implementation: R08 anchors the SECOND pattern tag
(14:3), R09 its loop-nested pattern tag (14:5). These are new prospective profile
decisions, not old diagnostic claims. New ordinary errors freeze categories and
source-defensible token anchors; wording need not mirror implementation. No
diagnostic was inferred from target feedback.

The original C12 same-function source and entire original20-case packet are
preserved byte-for-byte under historical/bae5, including old S_SCOPE expectation:
source66a6bdf4303169906d430a56daba4832c5f004e4;
packet50c765d1fb677a849deb19c9a25e8a0ab92d9494. Mechanical git hash-object reads
confirmed those exact frozen objects, without writing Git objects. A separate
candidate migration record expects ordinary checked11functions; it never edits
or relabels the old row. The historical copy is provenance, not a newly runnable
complete20-case directory (other original sources remain in its fixed Git pin).

Retain old C17/C18 cumulative8192 snapshot/normalized-budget regressions at their
full original graph/pin. For the new elaboration, preflight cumulative raw Node
cost BEFORE any clone; charge final normalized mixed continuations, all cleanup
arms and existing helpers cumulatively. Do not reset per function, count the
smaller raw form instead of the final form, or copy tails into every fallback.
Existing parser8192tokens/64KiB, graph256KiB and pattern/failure-scope8192 limits
stay unchanged. budgets.json, BUDGETS.md and eight complete pattern/match sources
now independently derive final8192/first-over8193 for both policies. Bkeep44 and
Breplace46 count all body Nodes, including two scalar helpers. Padding one OTHER
function by a single conversion Node produces the first excess while each
function remains below8192. Manual tokens are at most7210 and literal source
bytes at most21126; raw snapshot counts remain below8192. Preserve the separate
old raw preclone controls. Phase-allocation sentinels and omitted/reset counter
faults remain implementation-test obligations. No budget fixture was executed.

## Implementation and later qualification obligations

The current checker changes a pattern to a match whose selected arm is empty,
then publishes bindings into its surrounding lexical environment. Current scope
clean/recheck loses that continuing scope. Removing its same-function guard alone
cannot implement this contract. Preserve the selected lexical tail exactly once
when elaborating, constructor qualification and source spans; keep fresh typed
Bindings/Types between private planning and final ordinary Checked. The private
failure-site callback is not final custody validation or public facts authority.

Root first reviews/freezes this packet and manual budget derivation. Then normal/-O
admission, both emitter requests, actual full Core snapshots and style-aware
ABI, Reference and native guards/events/physical checks with correct declaring
provider grants, safe output retirement, and one real edit/preservation gate
remain distinct. Do not accept a compiler-derived expected answer. Relevant
counterfeits: RHS read twice, fallback conversion on success, fallback implicit
propagation, skipped ignored payload guard, lost/double cleanup, publication
before cleanup, unbound selected continuation and ambiguous Binding reuse.
No target actor/build plan is claimed by this authoring packet.

Do not author a large direct Core baseline before Root scope review. Its later
compact factored control must expose the same two scalar entries, exact input/
produced-payload guards, default/terminal/trapping cleanup, Err0 and keep/replace
conflicts, caller propagation, one retained read and exact provider grants. Give
Core helper/tail factoring equal freedom; never inflate it with duplicate bodies.
Core lacks Source domain/exact-Binding guarantees unless made explicit. Actual
Core ownership/shared-fault problems stay with Jeff#312; retain separate checked
trap paths and stop if current Core cannot admit a legitimate product. No Core
patch or interference with #315 is authorized here.

All histories are informed new composition cases, not held out. No2x/token,
performance, deployment, whole-agent, full custody theorem or native correctness
claim. Preserve E05 and earlier negative full-source studies. Conventional
test(surface) contract freeze must precede any eventual admission implementation;
Root owns shared specs/state/publication and selecting fresh actual tool approval.
