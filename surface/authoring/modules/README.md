# Reusable Surface contracts

Status: implementation experiment planned; no Surface import support is claimed.
The existing S0 candidate already supplies `import package.module;` and explicit
aliases. Reuse that direction instead of adding a prelude flag or textual include.
The [resource authoring comparison](../resources/nested/README.md) establishes
why moving declarations alone cannot be reported as a cold-source win.

## First useful boundary

Begin with reusable numeric domains and pure scalar/Result helper procedures.
Domain-only imports would exercise names but miss executable composition; full
resource modules would add terminal-policy authority before the namespace and
visibility boundary is independently qualified. Named sums, records, resources,
Core prototypes, re-exports and generic imports can follow separate admission
slices. The existing single-file resource client remains available unchanged.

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

The module root convention, development budgets, source-map/API representation
and exact migration rules for visibility need a concrete fixture and code review
before becoming normative. Existing single-file API behavior must not change
silently. Imported resource finalizers need an explicit authority/nominal mapping
study rather than stripping qualifiers to match a same-spelled Core declaration.
Product-shaped error reports also retain their separate public-ABI question;
modules do not choose a retry, cleanup or error-combination policy.
