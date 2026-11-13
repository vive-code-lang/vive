Independent inputs for contract388facc09 / issue#374. Root authors the Source
algorithm, explicit-wrapper and concrete negative bodies after this freeze.
No compiler/parser/emitter or Core/native target supplied these APIs or answers.

The main graph has exactly source.vive (word_forward_client) importing
word_forward_library.vive (word_forward_library) as lib. ALIASES.vive freezes
shorthand declarations; ENTRIES.vive freezes their exact explicit counterparts.
Both forms must expose identical selected APIs/fingerprints from APIS.json.
Library read_helper returns read_at(words,index); read_order returns
read_helper(words,index); flag returns its enabled Bool argument. These public
targets must have actual defined Source bodies. read_at stays private and uses
the existing exact span provider. provider.vive is byte-for-byte the existing
helper provider, including its unused count_words neighbor; no new algorithm.

at_index leaves words,index in target order. at_one binds numeric index1 and
leaves only words. reordered inherits index,words in that order, demonstrating
that the readonly root need not be the first target parameter. yes/no bind true
and false to enabled and leave the exact Words/view root unbound. The root never
becomes a scalar literal or inferred nominal Words domain. Remaining parameters
and results keep the target's canonical public contracts and ordinary guards.

CASES.json references existing helper answers without copying or calculating
numerical outputs. Resolve each original row, preserve its backing/origin,
selected outcome and final backing, then apply only the explicitly specified
public-input projection. The read rows reuse C03 at index1; at_one removes that
bound scalar input, while at_index/reordered keep it. The true/false rows reuse
H01/C02 after removing their old window endpoints; no windows occur here. Alias,
explicit, inline and shared callable paths are comparisons of the same reused
behaviors, not independent holdouts or new Core baselines. Existing Core controls
are referenced for provenance and must not be rerun/labeled as new baselines.

CONTROLS.md freezes a separate provider-free false-Bool alias/explicit graph and
a nominal Words scalar alias/explicit graph. The nominal control is admission/API
only, with the old nominal case retained by reference; no numerical row is added.
Private helper/provider names and nominal identities cannot be reached through
forwarding. Public target/type closure remains authoritative.

REFUSALS.json freezes independent refusal policy. Validate complete original
groups before linking and current Linked partitions without count/window syntax.
For resolved aliases, retained forwarding metadata must still resolve to the
current public actual target body; a synthesized body and post-link fn.public
are insufficient authority. Recheck exact root/mode, unbound root and target
order. Missing/overlapping/stale partitions, hidden targets, retargeted metadata
and bound roots cannot acquire authority from cached facts.

The complete graph must remain window-free, including unused library bodies.
Preserve delivered module/helper/provider window forwarding refusals and original
JSON objects. Keep old scalar/Bytes forwarding behavior unchanged. No chains,
prototype/operation targets, extra aliases/modules, count loops, mixed profiles,
new syntax, Core lowering, ABI, generic lifetime, Fault-finalization, performance
or whole-agent minimum2x claim follows. All execution is unrun at this freeze.
