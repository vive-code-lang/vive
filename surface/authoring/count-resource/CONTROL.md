# Handwritten Core control

`control.vive` is an authored, independently reviewed candidate. Its first actual
Core admission and declaration snapshot pass at `0f0169443`, using the tools
built at `a60355743`; only paired spec editorial files differ in current Core.
**Reference/native execution, callable ABI and importing privacy remain unrun.** It is
not generated Core and has no invented Source map or token result.

Both public entries keep three `val` word inputs and three fresh Report outputs.
The imported Reader representation remains private to its unchanged provider.
One private `close_report` helper consumes Reader on both exits, checks the
selected close payload after consumption and preserves both ordinary causes.
Outputs are assigned only after their selected checks. Live-owner modeled traps
close once and discard the cleanup payload before returning ordinary refusal.

The independent review found no semantic blocker for the selected word protocol.
That review did not establish actual Core admission. Root removed `early`'s constant-zero
kind local before freezing, using the existing certified read-only literal-call
facility. The subsequent real checker accepts that call and the concrete joins;
no checker rule or candidate source was changed to obtain admission.

Two omitted checks have explicit local premises: Count is checked <=3 at entry,
the index advances by1 only below that captured bound, and each added byte is
checked <=63. Thus index <=3 and sum <=189. Mode5's immutable Small check runs
once after acquisition and only for a positive trip count; `early` retains its
different positive/zero path. These are conditional review arguments, not new
Core range theorems or permission to remove entry/provider checks.

Follow [the protocol](PLAN.md) before counting. The intended import is relative
to this public file. New informed boundary literals and the separately qualified
close-success-payload adapter are prerequisites to the complete behavior replay.
The first checker, snapshot, privacy and export results need retained source/tool
pins and first failures. Core words do not acquire Surface's nominal scalar,
immutable-index or whole-profile guarantees merely by matching this corpus.
