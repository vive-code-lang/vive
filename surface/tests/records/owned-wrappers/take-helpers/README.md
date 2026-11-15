# Private consuming wrapper-input candidate

This unrun packet derives its standalone vector schema from frozen41527984b,
but moves unpack/pop/release into one private `consume(take bundle:Bundle,...)`.
The helper extension is currently unsupported and prospective, informed by the
existing local wrapper implementation; no production syntax freeze follows.
Six literal forecasts and four static actors were authored without target,
compiler/parser/model execution. Apply each replacement before its append.

A valid call transfers the exact wrapper duty after argument evaluation/guards.
Before unpack, traps must settle wrapper delegation; afterward, cleanup belongs
to the extracted child. Empty pop returns consumed Err0 after explicit release,
not a trap or retained wrapper. Both pop branches explicitly release the child.
Metadata guards remain Wide0..63 versus Meta0..17 and Small0..2, never raw-word
permission. Only finite child content and Referenceheap-empty are observable;
no event/free/exact-instance protocol is inferred from the adapter.

Integration seams (guidance only; no implementation):
1. `Checked._prepare` needs private body + explicit take wrapper input; keep result/edit/view/public fences.
2. `Checked.call_arguments` must resolve one exact wrapper binding, not scalar evaluation or record snapshots.
3. `ownership.expression` must consume that innermost duty once after all actuals; reject repeat use/duplicates.
4. `ownership.check_ownership` entry must include wrapper bindings; take exits must have no surviving input duty.
5. `Emitter.taken_owner` must recognize wrapper take input and keep pre-entry guards in caller custody.
6. `Emitter.function` must reuse its typed incoming wrapper slot, not allocate/set a copied word slot.
7. `ProcedureEmitter.call/procedure` need typed wrapper formals and consuming exit/trap routing, not word flattening.
8. Destructive unpack must replace wrapper cleanup with child cleanup; do not generalize scope or wrapper-result admission.
