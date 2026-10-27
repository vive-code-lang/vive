# Bounded module acceptance corpus

The corpus was frozen before implementation at `b5cb22cf`. The local loader
now admits the pure graph and rejects the eleven refused sources; full-flow
qualification is pending. This is not yet a published module language contract.

The 36 literal cases cover qualified and aliased calls, one shared nominal through
a diamond, private helper name isolation, equal-range explicit conversions,
ordinary error zero and one, input guards and an imported narrowing trap. The
eleven source refusals preserve privacy, nominal distinction, declaration paths,
closed exported signatures, cycle rejection and whole-import validation.
No oracle calls the compiler or derives expectations from emitted Core.

The entry file's parent is the proposed development module root. A dotted import
resolves to the corresponding relative `.vive` path under that root; its declared
module name must match. One canonical file is loaded once even through aliases
or a diamond. Absolute roots do not enter nominal identities or public summaries.
The initial fixtures use one directory; nested-path and symlink cases follow as
filesystem holdouts before release. This rule is an experiment, not a package
manager, source include or production module freeze.

Before enabling imports, add filesystem and dependency-edit witnesses alongside
these literal cases: reject escape through symlinks, bound cycles/aggregate work,
identify dependency diagnostics/source maps, and invalidate stale edit revisions
after a dependency changes. A private body change can preserve the public contract
fingerprint while changing execution. The module loader cannot erase that change.

For full-flow qualification, submit every generated client to Core, then compare
Reference and native C at O0/O2 and with ASan/UBSan under both C compilers and both
call strategies. Public traps must leave output sentinels untouched. A separately
admitted wrong private-helper/body mutation must fail the independent oracle.
No foreign grant is needed by these pure modules; this corpus does not qualify
resource finalizer imports, borrowed types, host views or cancellation.

Existing single-file examples and APIs remain regression controls. Imported
public boundaries require explicit public domains and closed signatures; private
types cannot leak through those interfaces. Keep nominal identity independent of
range equality or aliases, and keep the root's legacy behavior explicit during
migration. Read the [experiment plan](../../authoring/modules/README.md).


Implementation qualification uses `replay.py` and the independent `observer.c`.
The six unit groups also exercise alias-neutral API fingerprints, diamond reuse,
private name isolation, dependency snapshot changes, file-aware maps and in-root
nested imports. Development loading is bounded to 32 files, depth 16 and 256 KiB
aggregate source, retaining the individual 64 KiB lexical limit. Filesystem
escape and graph over-budget refusals are checked independently of code emission.
Existing single-file behavior remains a separate regression control.
