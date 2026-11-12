# Incoming-pair relative direction — independent input freeze

This is a small useful consumer of checked one-hop Bool fields, not a compiler
feature proposal. Inputs/manual answers are frozen before Source/Core checking
or runtime of these new files. Root owns integration and qualification.

The public Source entry takes whole incoming `Condition` and `IndexField` roots.
It snapshots condition.desc, then indexed.desc, exactly once each; it returns
Direction1 for matching directions and2 for opposite directions. Direction is
1..2, not the complete ordering policy's Code0..2. This function classifies only
relative direction; it establishes neither name/prefix eligibility nor index
coherence. There is no skip branch in the correct policy.

Use the ACTUAL Core host declarations imported by provider.vive. Their complete
public schemas retain Condition.fields:slice.str and IndexField.name:str even
though this policy reads only their Bool desc leaves. Do not substitute a smaller
same-shaped host or infer a Source domain from metadata. No word leaf exists in
the ordering schemas, so numeric conversion is not exercised here.

The four CASES explicitly reuse the original single-field direction histories
from behavior.json at4dcb3af2d. Original Order/Index objects and reason/code remain
recorded. The harness may pass references to their first original Condition and
IndexField; selection belongs to host input setup and is charged equally in all
arms, not a new Source child-projection grant or packed policy representation.
Both typed roots and original backing must remain live for the synchronous call.

This helper cannot replace the indexed loop in algorithm/source.vive: Source
still cannot select/pass its derived Condition/IndexField. Slices, strings,
indexing, nested paths, stored/returned host intermediates, resources and mutation
remain outside this gate. The actual provider also imports historical ordering_host;
none of the three policies may call it or hide its cost from cold accounting.

The explicit-accessor control calls two transparent Bool readers, with no hidden
classification. Their actual Core bodies always succeed. Named Err fallback is
existing interface ceremony, not an ordinary field refusal claim; diagnostic
lying-getter outcomes are not part of these four typed-field histories.
Handwritten Core reads the same roots and computes XOR+1. Generated Core is not
the authoring baseline.

Qualification: fresh complete checked provider schemas; Source/API/context and
both lowerers; ordinary Core admission; static Reference plus safe/raw original-
object native Rust at O0/O3. Review the changed two-host raw marshal signature
rather than copying the prior host-plus-word companion blindly. Preserve existing
public by-value ABI adoption: failure-carrier and caller-sentinel observations are
different; these four valid Bool rows all return successfully.

Each native callback trace must be Condition.desc then IndexField.desc, including
asymmetric Bool rows. Trace effects are legitimate bounded unprojected observer
state, not physical memory-load counters. CASES separately proposes one admitted
wrong short-circuit policy that skips the second callback when first isfalse;
its wrong answer on the asymmetric false/true row is predicted, not measured.
It is not an additional independent correct history or an executed mutation gate.

Existing full-policy costs remain the baseline diagnosis: Source529/538 tokens,
Core prefix423/427 (component-only), shared provider+host936/937 under the two
retained tokenizers. Paired cold two-entry totals1767/1791 Surface vs1466/1471
Core are not this new task's counts. Charge actual complete new provider/import,
prototypes, original-object selection, binding and generated deployment before
reporting a comparison. No local ratio, speedup, binary win or minimum2x agent
result is established by this freeze. See algorithm/COSTS.md/comparison-plan.json.
