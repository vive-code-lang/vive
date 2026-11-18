# Exact match results from ground arms

S-OUTCOME-022 removes only unnecessary result annotations when arm roots already
supply one unique exact type. Numeric literals retain nominal ambiguity; true
and false already have builtin Bool. One bounded anchor scan supplies the exact
context before ordinary arm checking. Existing authority and join shapes remain.

## Recorded qualification

The eleven-file packet is frozen at `41c3bc99f`. Its corrected baseline uses
tools `82a915d0a` and exits 0 for all 120 expected statuses: 102 successful
commands and 18 `S_INFERENCE` refusals with exit 2. The first attempt stopped
after 24 commands because Root supplied a library-only CLI flag to pure probes.
That failure is preserved; no source or behavioral expectation was changed.

| Check | Source / tools | Actual result |
| --- | --- | --- |
| All five tools | `38170e2aa` | Exit 0; 57.280 seconds |
| Focused checks | `38170e2aa` | Exit 0; 136 methods, 16.768 unittest seconds |
| Unchecked/mapping-only controls | `38170e2aa` | Exit 0; 1.137 seconds |
| Reference/native matrix | `c0714a2c5` / `38170e2aa` | Exit 0; all 514 expected statuses |

The runtime matrix has 513 successful commands and one required refusal for a
missing reachable-provider grant. It compares 104 Reference and 208 native
observations across 52 source maps. Twelve record histories are reused; fourteen
scalar inputs are new. Both call modes and native O0/O2 agree with their frozen
expectations. All 20 generated-C pairs and 40 ELF pairs are byte-identical across
explicit and inferred forms. This finite artifact identity is not a speed or
size improvement. All 80 owned ELFs were retired, recovering 1,310,720 allocated
bytes.

The earlier full regression passes 2,973 methods at source
`e9b661f1a895e59b8183f6cf987eaf3f59b26bbc` / tools
`82a915d0aee79585ceb33510bc7e13c6395d1ce4`. It predates this extension;
no fresh post-inference full pass is claimed.

## Reused and new cohorts

Frozen packet `41c3bc99f422616d78a1ae87bc18787f2b25c178` preserves eleven files.
Its control is exactly the prior explicit record-match candidate. The inferred
candidate removes only two picked:Pair and one picked:Nest annotations. Copied
CASES, API-SELECTION and OBSERVER are byte-identical; module, selected signatures,
provider declarations, scalar wrappers and all twelve value/trap/trace/canary/
sentinel recipes remain. Those are reused histories, not new independent cases
or automatically fresh runtime credit. Use API-SELECTION.entries for exact
Gate/Score roots and canonical fingerprints, preserving earlier API corrections.

Seven [positive probe pairs](POSITIVES.json) remove one annotation each and add
fourteen independent scalar inputs. Payload-derived N in both arm orders,
explicit helper results, payload shadowing an outer incompatible Other, nested
literal context in both outer orders and intrinsic Bool are separate controls.
Nested matches receive the outer ground context before full arm checking.

Eight [specific refusal pairs](FENCES.json) retain literal-only ambiguity,
later-use refusal, conflicting nominal identities in both orders, invalid
unselected constants, ungrounded nested literals, payload escape and Bool versus
a numeric Bit0..1 domain. Every valid explicit control must admit first. The
[adoption](ADOPTION.json) changes only the exact old record missing-result-context
row; the old scalar unanchored-literals refusal and earlier API/native corrections
remain byte-identical. A type discovered by inference cannot authorize a result
shape or host path that its existing profile rejects.

## Boundary and cost

The scan reads only already-ground arm-root evidence. It does not recursively
check arm expressions, emit template requests, type helper bodies, infer public
contracts, revisit later statements or select a numeric default. It structurally
uses the arm's exact payload scope and requires all anchors to agree nominally.
The normal checker still validates every arm once, including unselected invalid
code, effects, layouts and budgets. The scrutinee is checked once; the explicit
known-context fast path retains its prior order and behavior.

All S016/S021 result/payload shapes, S018/S019/S020 resource certificates, native
record ABI gates, actual provider grants, cleanup snapshots and trap publication
rules remain. Provider-free flat record exports and actual provider-bound or
unsupported compound refusals retain their existing admission. No new parser,
lowering/Core instruction, calling convention, ABI, proof or authority is added.

Keep Source/API/Core/probe observations separate from actual native callback,
canary and sentinel evidence. Earlier D287 full/runtime qualification is not a
fresh passing result for this successor. Fewer annotations establish no measured
compiler/runtime speed, binary-size, token ratio or whole-agent gain.

## Restore the original receipts

The verified [evidence summary](../../../docs/research/results/match-result-inference-linux-20261118.json)
records archive identity, original failures, source/tool pins and every restore
check. Upload, fresh download, exact member/mode/hash validation, standard restore
and optimized saved inspection each exit 0.

```sh
python3 scripts/artifacts.py restore match-result-inference-linux-20261118 --from release
```

A later compiler-model intake at `25a9184ef` has separate build, 160-method and
three-cell Reference/native checks in the maintained checkpoint. Its eight
Reference / sixteen native observations do not replace or enlarge the original
26-context cohort. No fresh full regression or controlled speed comparison is
claimed for that intake.
