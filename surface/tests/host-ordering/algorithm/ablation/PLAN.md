# Same-accessor compression ablations

**Frozen design; candidate files, qualification and measurement are unrun.**
This informed development experiment preserves the earlier negative comparison;
it is not a held-out task or a prediction of the minimum 2× result.

The [manifest](manifest.json) pins the actual sources, literal oracles, edit
boundaries and accounting rules. Read [COSTS.md](../COSTS.md) and the
[comparison contract](../comparison-plan.json) for the fixed six fallible word
accessors, Count/Bool limits, public outcomes and trusted host premises.

## Four treatments

| Arm | Local policy syntax | Accessor interface |
| --- | --- | --- |
| A0 | Existing initializer + explicit match | Existing local declarations/prototypes |
| A1 | Exactly six refutable scalar bindings | Same local declarations/prototypes |
| A2 | Existing initializer + explicit match | Existing public wrapper module |
| A3 | A1's six bindings | A2's identical wrapper module |

A1 replaces only each getter's initializer/match with
`Ok(name) := getter(...) else { return Err(0); }`. A2 changes the six callee
references to the existing public wrappers and removes superseded local
Count/CountRead/BitRead declarations and six prototypes. It retains public
Code/Reply and all policy statements. A3 combines precisely those changes.
Do not simplify the loop, substitute `?`, change providers, introduce typed
Boolean getters or call the historical `ordering_host` policy.

All arms preserve the public `host_algorithm.run` contract, exact checked host
schema, selected evaluation order, ordinary Err(0), Ok(0), selected domain traps
and skipped invalid getters. Wrapper modules change internal nominal names;
they do not permit structural conversion or redefine the public result.

## Legal reuse and complete charges

The existing hyphenated wrapper filename cannot be imported under its declared
`host_accessor_wrappers` identity. Materialize its **exact bytes** as
`host_accessor_wrappers.vive` beside the isolated importer, then use
`import host_accessor_wrappers as a;`. Record original blob and logical/canonical
placement. Do not rename its module, edit its prototypes or use a symlink escaping
the entry directory. Imported wrappers are callable, not new root exports.

Let Lx be each complete policy file, W the complete six-wrapper file, K the
complete independent two-entry Core file, P the complete provider and H the
complete original host import. Encode files independently; charge real import
materialization consistently. The original host contains historical declarations
even when the new policy does not call them.

| Scope | Surface | Core | Interpretation |
| --- | --- | --- | --- |
| Actual primary load, A0/A1 | Lx + P + H | K + P + H | Unequal companion scope; no primary ratio |
| Actual primary load, A2/A3 | Lx + W + P + H | K + P + H | Same restriction |
| Policy + Count companion, all arms | Lx + W + P + H | K + P + H | Matched public roles; complete actual files |

Count W once when it supplies both imported accessors and the Count companion.
Charge all six wrappers, including unused functions. Keep the original component
diagnostic and complete-file results visible; the extracted Core prefix is not
a separately qualified program. Neither generated Core nor Rust is an authored
Core baseline.

Reuse scenarios N=1,10,100 are source-only declarations, not agent savings. Both
languages may share checked helpers, prototypes and Count setup. Do not compare
N Surface policies plus one W against N complete Core files with N companions
and call that the strongest reusable Core denominator. Before a cross-language
N>1 ratio, freeze and qualify both actual factored closures and exact counted
files. Identical callers share one policy on **both** sides; count their actual
caller source rather than N copies of the same implementation. Historical
accounting formulas and results remain immutable and explicitly scoped.

## Qualification before counting

1. Review this design, then freeze exact candidate files/materialization records.
   The original [36 literals](../../behavior.json) and [14 controlled histories](../controlled-source-plan.json)
   remain the only ordering answers. Thirteen controlled cases use the policy;
   the upper-Count case uses the unchanged one-getter wrapper, never a huge loop.
2. Check actual Source/provider graphs, selected/full APIs, canonical fingerprints,
   four host schemas, ordered Core ABI and generated call graph with matching
   immutable Core tools. Retain contexts/maps and raw failed attempts. Preserve
   exact private prototypes and explicit whole-root view parameters.
3. Replay both emission styles through checked Core, Reference and safe original
   host-object Rust O0/O3 observers against the same literals and substitutions.
   Keep input stability, unchanged-input and allocator observations within their
   existing finite trust limits. No command total is promised before the receiver
   program is independently enumerated.
4. Keep the [pattern-binding integration gates](../../../pattern-bindings/cases.json)
   separate: provider-produced invalid/discarded payloads, observable evaluation
   order/count, custody, maps/context and stale/rejected edits. Pure scalar
   qualification is not evidence for those boundaries.
5. Only then run the pinned accountant and report within-Surface A1/A2/A3 versus
   A0 alongside each fair-scope Core comparison. Retain the negative A0 result.
   Teaching, retrieval, queries, failures/repairs and host setup stay visible as
   unmeasured costs until the separate failure-inclusive whole-agent study.

Direct typed-host comparison B, compilation/runtime timings, binary/deployment
size, broad resources/concurrency and the whole-agent minimum 2× gate are outside
this experiment. Passing a local threshold would not finish the language or the
improvement work.
