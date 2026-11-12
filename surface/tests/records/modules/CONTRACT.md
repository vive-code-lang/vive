# Proposed private record modules behind public scalar wrappers

This focused module completion keeps scalar records private. An imported library
may use its private record declarations, constructors, projections and explicit
private helper signatures inside a public **scalar** wrapper. Importers invoke
that wrapper through the existing two-input/one-output scalar ABI. They cannot
name the private record type/constructor or call the private helper. No public
record signature, record value transport, owner/loan/host field, nested record,
generic, field mutation or local-shadow/import ambiguity extension is proposed.

The alpha library directly reuses #335's primary, guard-order and four-field
Sources, changing only the module name and making Wide public for its public
scalar wrapper. An unused private record is added to test whole-module revision
freshness without affecting behavior. Beta's private Pair has amount:Span and
flip:Bool, distinct from alpha.Pair's left:Count and ready:Bool. Same spelling
never creates a shared nominal. The three-module collision client invokes both
public scalar wrappers and retains the original numeric value. No permanent
module/field ceiling is introduced; fixtures use two or three modules only.

CASES uses accepted.files maps and behavior.accepted IDs. All eleven earlier
numeric/guard/sentinel rows are explicitly reused; one collision replay reuses
B02 again. They are module-composition replays, not new independent histories.
The existing record observer remains the runtime target. First-failing-guard
qualification remains separately open: native false/sentinel is not order proof.

Proposed diagnostics follow existing privacy/type conventions: S_VISIBILITY for
foreign private constructor/type/helper access, S_TYPE for projecting a record
field from the wrapper's scalar result. Root must adopt these expectations before
implementation; no diagnostic is taken from implementation output.

Public scalar APIs expose alpha.Wide only, without private records/Count/Tiny.
Agent context is richer than native ABI: selecting alpha.echo closes alpha.Pair's
ordered fields and alpha.Count; beta.echo closes beta.Pair and beta.Span. Expanded
run dependencies include wrapper/echo bodies and all their qualified record/
domain contracts, with alpha.Tiny only in the guard variant. Private Unused stays
out of selected context. Everything must remain JSON serializable.

Changing only Unused's field name leaves public API and selected Pair context
unchanged, but changes complete module Source/context revisions and invalidates
the previous loaded graph. The importing entry's bytes remain unchanged. This
checks existing source freshness rather than inventing a new provenance system.

All compilation/runtime checks are UNRUN by the independent author. No compiler
implementation was read, no shared files were edited and no commit was made.
Only JSON/literal assembly checks have run. Positional construction remains the
selected development convention, not production syntax freeze. No agent-token,
performance, size or native-theorem claim follows.
