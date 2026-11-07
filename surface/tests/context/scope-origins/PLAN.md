# Internal scoped origins: implementation selection

The manual sources and 29 complete fact expectations are frozen before compiler
feedback. They describe an internal prototype, not a new public language rule.
The reviewed compiler baseline is b45e74da4c5e3a9efa9644350e78401b07ee496a
at ab9ed05a68a6c6b9c60c03f4dfb2c993f104c407. Read CONTRACT.md, REVIEW.md and
the unchanged earlier custody controls before implementing.

Use one exact-bool `trace_authored_origins=False` option through the actual
load/Graph/probe/check_parsed path. Default-off must not construct, import or
walk an origin ledger. The option is orthogonal to SourceProfile and grants no
admission. No caller-supplied trace or planning callback is accepted.

Use the separate internal `index_scope_origins(source, checked, *, source_name)`
consumer. Keep ordinary `index_authored` marked-unit ambiguous-origin refusals,
even on traced programs. Missing trace refuses as ambiguous-origin; a successful
ordinary program outside the structural pilot refuses origins as profile.
Corrupt/lost/duplicate origin correspondences refuse as correspondence; changed
checked/ledger/index metadata after indexing refuses as stale-model. Existing
selection, source-mismatch and budget reasons retain their meanings. N15's
prospective unavailable category therefore selects the existing profile reason.
No exact new explanatory message wording is frozen.

The pilot is structural: one private ordinary resource family, the frozen
standalone scalar Result/one-marker/one-pattern shape, bodyless prototypes and
ordinary wrappers. Reader is the test fixture's nominal name, not authority
inferred from spelling. Broader supported Source programs keep their admission
and ordinary diagnostics while origin availability remains explicit. The new
index is not exposed through public context, captured requests or editor flags.

Capture source identity at the actual parse used for checking. Preserve explicit
clone/marker/clean/continuation lineage and a closed authored/synthetic partition.
Resolve declarations to fresh final Bindings only after complete ordinary
checking and custody. Include prototype parameters and exact lexical visibility;
map before-evaluation entries and exclude generated cleanup/outcome/trap targets.
Keep all current syntax/call/expansion/collector budgets. Retain no prepared
Binding, Type or Function as final authority.

Protect checked single_owner_functions plus the finalized ledger and index
metadata. Share one checked snapshot; use shallow object references and immutable
primitive rows for index/ledger snapshots. Verified authored spelling drives
both display and shadow lookup; actual ownership always uses final Bindings.

First qualify default-off/on API and complete Core/map product equality, normal
diagnostic precedence, all 29 literal facts and the 17 fault/refusal groups.
Two additive sources remain admission-unrun; a failed Source prerequisite is
not a successful origin refusal. Preserve the earlier 11-state/A09/A11 controls.
Record first failures without changing the manual answers to match code.

Root owns integration and publication. Implement in an isolated source checkout,
with small Conventional Commits and no Core builds or live provider queries.
Normal/optimized Source components precede Root's separate actual product/runtime
selection. This prototype establishes no native theorem, public fact/edit basis,
new resource guarantee, performance/size or minimum 2x whole-agent result.
