# Reusable Surface contracts

This study records the first pure-module experiment and its original design
questions. For current import and visibility rules, read
[S-MODULE-001](../../spec/SPEC.md#s-module-001). To see what sharing actually
saves across one, two and eight clients, compare the
[scalar helpers](reuse/README.md) and [error policies](outcome-reuse/README.md).
The [resource forwarding study](resource-forwarders/README.md) also charges
the provider implementation that each client depends on.

## First useful boundary

Begin with reusable numeric domains and pure scalar/Result helper procedures.
Domain-only imports would exercise names but miss executable composition; full
resource modules would add terminal-policy authority before the namespace and
visibility boundary is independently qualified. The [named-outcome extension](../../tests/modules/outcomes/README.md) now has
finite Core/reference/native evidence for shared pure result contracts. Records,
resources, Core prototypes, re-exports and generic imports remain separate
admission slices. The existing single-file resource client remains available unchanged.

A module must retain one canonical nominal identity regardless of how callers
alias it or how a diamond dependency reaches it. Equal ranges in two modules
remain different domains. Imported members are qualified; importing a module
must not silently open its private names. Public helper signatures must remain
closed and usable without private inference across module boundaries. Internal
helpers can use the current bounded monomorphic inference.

Use an explicit, deterministic project-relative loading rule. The implementation
must document how an entry establishes its root, verify imported declared names,
reject escape through symlinks and report dependency locations. No network lookup,
implicit package installation, process-wide registry or runtime module loader is
needed for this slice. Cycles and aggregate loading/inference budgets must fail
with bounded diagnostics. Names are resolved before lowering to existing Core.

A public API fingerprint describes the selected closed contract; a private-body
edit need not change it. An executable/edit revision must still detect changed
dependency contents. Do not reuse a single-file revision token to accept a patch
against stale imported source. Keep contract identity and source freshness as
separate checks. Imported diagnostics and emitted source maps must identify the
actual originating file, not a concatenated synthetic line number.

## Independent acceptance cases

Freeze literal results and refused sources before enabling the profile:

- A public domain and helper imported directly, under an alias and through a
  diamond give identical values and one nominal identity.
- Equal-range domains from two modules reject implicit interchange; an explicit
  checked conversion retains ordinary range guards.
- A public helper can call its own private helper; the importing client cannot
  name that helper or a private domain directly. Two modules may reuse private
  names without collision. Invalid exported signatures fail closed.
- Missing modules, mismatched declared paths, duplicate qualifiers, import cycles,
  path escapes and budget exhaustion produce located refusals with no artifact.
- Both Result exits preserve zero and boundary payloads. A trap in an imported
  helper publishes no public output; both call strategies reach actual Core
  admission, Reference and native execution.
- A dependency-body edit changes execution and invalidates a stale edit token
  while leaving its unchanged public contract fingerprint stable. A domain or
  signature change updates the dependent summary. Diagnostics and source maps
  point to the dependency, including after aliases and diamond loading.
- Reverse source/declaration order and use identical private names in unrelated
  modules as later holdouts. Inject an admitted wrong dependency/body to ensure
  the behavioral oracle detects more than successful parsing.

Measure cold source with every module body and import, then explicit two-client
and eight-client reuse. Give Core equivalent ordinary helpers/imports. Count
retrieved contracts, tool output, dependency snapshots and repairs in a separate
whole-task study. A smaller edited file alone is not lower total agent cost.

## Keep these decisions open

The entry-directory root, development budgets, file-aware maps and stricter
public-domain migration are now specified for this bounded profile. Package
roots, separate compilation, cache identities and larger profiles remain open. Existing single-file API behavior must not change
silently. Imported resource finalizers need an explicit authority/nominal mapping
study rather than stripping qualifiers to match a same-spelled Core declaration.
Product-shaped error reports also retain their separate public-ABI question;
modules do not choose a retry, cleanup or error-combination policy.

## Qualification and next experiment

The original 36 cases and eleven refusals were frozen at `b5cb22cf`. Both
compilers and lowering strategies pass through real Core/reference/native output;
[the corpus guide](../../tests/modules/README.md) retains the original and later
source/tool revisions. Six preimplementation tool cases check graph revisions,
actual imported-body retrieval and refused stale edits. A later execution replay
checks the edited root and a changed dependency through the native path.

The [one/two/eight-client study](reuse/README.md) is now execution-qualified and
counted. Its strongest Surface/Core source ratios are 0.667/0.667/0.720, not meeting the
minimum source gate; shared helpers help both languages. Structured retrieval
also loses to complete source on these tiny modules. Keep all controls and
negative findings. Evaluate a checked-source fallback before adding more metadata
or syntax; resource module boundaries remain a separate contract. The named-outcome
extension preserves nominal errors and public payload closure; its authoring
cost and broader reuse still need independent measurements.
