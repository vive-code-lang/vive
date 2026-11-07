# Independent source review of ROOT-ELABORATION

Read-only design review; no implementation/import/query/test/build/target.
The direct top-level acquired-region case has a defensible identity/ordering
argument, subject to the concrete conditions below. This is not qualification.

1. **Capture IDs in check_parsed, not Graph.check.** modules.Graph.check's
   standalone scope path calls probe(entry.text), which constructs a NEW parser.
   Graph-level preflight Nodes do not reach private preparation. Inside
   check_parsed, after its parsed.parse and before markers, the current markers
   routine retains pattern objects and pattern_bindings.check mutates each same
   object in place. Checking preserves the root identity on this path; inference
   learns Types without replacing it. A Graph-ID handoff would lose tracking.

2. Keep strong `(node,function,tag)` associations, not only an unchecked id/tag
   cache. Require every captured object is still present exactly once in that
   function after preparation, kind ordinary match, one RHS, exactly two Result
   arms, exactly one selected arm with the saved tag. Its selected children must
   be empty before attaching the tail. Account for every captured pattern exactly
   once during rebuild; missing/extra/mutated metadata must fail, never silently
   fall back to ordinary clean. Current nodes remain reachable, but these checks
   make a later cloning/refactor failure explicit. Nested fallback patterns are
   raw_clone'd into DIFFERENT objects; the raw all-function one-pattern gate must
   reject them before preparation/cloning, including unused/nested syntax.

3. **One using does not imply one owner.** ownership.expression explicitly allows
   TWO live owners outside count_resource_profile. Counterexample:
   `using ... h := open_reader(); match open_reader() { Ok(h2) => { ... close h2 ... }
   Err(e) => { ... } } ... pattern ...` can use ordinary explicit custody for h2.
   One-marker/one-pattern/no-loop syntax alone admits it. Check actual OwnerCall
   acquire plans and the transitive acquiring-helper closure for NEW mixed
   functions, with a precise first-slice rule. Do not infer from callee names.
   Preserve ordinary pattern/type/ownership diagnostics first where the packet
   requires them. Restrict only the new mixed profile, not existing ordinary
   matches, unmarked helpers or all graphs with two declared resource names.

4. **Placement is not frozen precisely enough yet.** One pattern/using/no-loop
   still permits a pattern BEFORE using, AFTER consuming close, inside an if,
   inside an ordinary match arm, or a conditional using with a pattern elsewhere.
   The packet says straight-line/acquired-region and tests only direct placement.
   Simplest first admission is a direct pattern in the same raw statement list
   after the direct marker, with no intervening owner-consuming/acquiring action;
   if broader placement is intended, freeze it explicitly. Generated acquisition
   matches change list containers, so a saved original-list pointer cannot locate
   the final tail. Use the pattern's ACTUAL immediate list at rebuild time.
   A nested-if implementation must move only its inner tail, leaving the outer
   close once outside; moving an enclosing tail changes scope and duplicates work.

5. **Prefix propagation is a distinct untested interaction.** A valid scalar
   `ready := helper()?;` between using and pattern causes _Expand.statements to
   recursively rebuild the remainder as a propagation-success continuation.
   The tracked pattern must still be found there exactly once. Pattern RHS and
   tail must never run on the prefix Err edge, which cleans up exactly once.
   Current16 histories have no such prefix. Either exclude this first placement
   or freeze a causal prefix-Err/prefix-Ok pair; final checking alone cannot prove
   once-only evaluation/order.

6. The advertised scalar Result rule includes currently UNTESTED forms:
   `Err(e) := ...`, `Ok(_) := ...`, and `r := read_reader(h); Ok(v) := r ...`.
   Numeric-domain/Bool wording also promises Bool payloads, while this packet
   tests numeric Byte/Code only. Distinct RHS versus enclosing Err-domain
   contracts with explicit fallback mapping are not tested either; cleanup carry
   must keep fn.result.err, not borrow the pattern RHS error type. C12 already
   covers a different successful Byte→Total contract, but not different errors.
   Select by saved tag, never arm0 or assumed Ok. Minimal Err control: readErr7,
   closeOk, selected tail returns Err(e)=Err7; readOk7 instead must take its
   terminal fallback. Wildcard needs produced Byte64 guarding despite no binding.
   Local-Result RHS must retain its prefix declaration and complete copyable
   contract. C12 migration covers a Source helper RHS, but not these forms.
   Freeze representative cases or explicitly narrow admission before claiming
   all ordinary Result patterns. Named sums remain outside this first Result-only
   slice; owning/genuine VariantCall errors must retain their deliberate causes.

7. A terminal fallback can explicitly close h then return Ok(0); normal custody
   permits it, unlike R10's Ok return with h still live. Current positives test
   only Err/narrowing fallback. Clarify whether this valid recovery is promised.
   Do not syntactically demand Err before ordinary checking, masking R10's
   S_RESOURCE. Likewise a pattern after an explicit close is syntactically mixed
   but no longer has a live scope obligation; distinguish lexical region from
   live-owner eligibility instead of accidentally admitting both.

8. **Consumed close/trap correctness has a concrete existing anchor.** Ownership
   visits a take call before propagation, removing h; its propagation is not a
   failure-site rewrite. Keep the4-node explicit close and10/12-node live Err
   rewrite distinction. Moving the tail cannot resurrect a marked live owner or
   add cleanup to already consumed close. Lowering's owner_call switches to the
   outer trap before produced-payload guards; owner_cleanup deliberately ignores
   ordinary cleanup payloads during a pending trap. S13–16 target these states.

9. Clean the match/selected arm once and graft a once-rebuilt tail onto that
   already charged arm, or an equivalent single reconstruction. Do not clean
   the tail then clean it again through the arm, discard a charged empty arm,
   or clone the tail per alternative. Preserve constructor metadata, binder
   tokens and source spans; no private Binding/Type enters final nodes. The
   original pattern checks BEFORE movement are essential: naive nested-match
   lowering wrongly permits R03's duplicate local. Then reconstruct fresh
   function bindings/parameter types and run final ordinary Checked without the
   planner callback. Keep global44/46 budget contracts and unmarked normalized
   helper charges; extra throwaway Nodes would invalidate those exact counts.

Raw/source guards need matching decisions in Graph.check and direct probe/
check_parsed, so internal callers cannot bypass the bounded profile after marker
erasure. First-slice Core targets/host/Bytes/loop/import exclusions remain explicit;
do not remove unrelated raw count/instance checks. No Core/Flow work is needed
for this proposal; if actual generated ownership joins fail, stop for Jeff#312.

Before freeze, the actionable gaps are typed extra-acquisition restriction,
direct placement/prefix definition, and selected-tag/wildcard/local-RHS/recovery
coverage or explicit exclusions. The id-map technique alone decides none of
these language boundaries. No source or behavioral expectation was changed by
this review.
