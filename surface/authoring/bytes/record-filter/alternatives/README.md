# Byte-client simplification candidates

The [four additive guard histories](GUARDS.md) were frozen at `7a4ce33e4`
before candidate admission/execution. They extend the original sixteen without
changing them. These are informed development comparisons, not blind holdouts.
Both complete candidate programs are unrun at this source checkpoint.

[pattern.vive](pattern.vive) uses four existing S-OUTCOME-007 refutable bindings
instead of nested scalar matches. Its declarations, provider, while loop and
three-way Record match/real continue stay unchanged. Every else explicitly
returns Err(2); successful names enter their enclosing scalar scope. No new
pattern, view, owning payload or mapper syntax is introduced.

[lean-core.vive](lean-core.vive) simplifies the independently authored control.
The [manual induction](CORE-REVIEW.md) removes only checks/copies implied by
retained entry, byte and total guards. Selected size17 must still trap before
length Err0, and both field calls still guard Byte255. This argument is not a
machine-checked source/native refinement proof or a new independent algorithm.

Qualify full APIs/typed snapshots and actual Reference/native behavior before
using these candidates in a cost claim. Keep both old controls and their exact
receipts. Compare the stronger Core too; a gain against a larger old control
cannot establish the minimum source/whole-agent gate. No model requests run.
Existing Surface S-OUTCOME-007/S-LIBRARY-003 and Core VC-005 suffice; neither
paired language semantics nor the compiler implementation changes here.
