# Bounded module acceptance corpus

The corpus was frozen before implementation at `b5cb22cf`. The initial loader
passes all 36 cases through both call strategies, Core admission, Reference and
native O0/O2/ASan+UBSan under Clang and GCC. The
[retained observations](../../../docs/spec/results/surface-modules.json) identify
source `4f458f95` and Core tools `9afe4767`. This finite profile is not a production
module freeze or a general compiler-correctness proof.

The 36 literal cases cover qualified and aliased calls, one shared nominal through
a diamond, private helper name isolation, equal-range explicit conversions,
ordinary error zero and one, input guards and an imported narrowing trap. The
eleven source refusals preserve privacy, nominal distinction, declaration paths,
closed exported signatures, cycle rejection and whole-import validation.
No oracle calls the compiler or derives expectations from emitted Core.

The entry file's parent is the development module root. A dotted import
resolves to the corresponding relative `.vive` path under that root; its declared
module name must match. One canonical file is loaded once even through aliases
or a diamond. Absolute roots do not enter nominal identities or public summaries.
The initial fixtures use one directory; independent unit cases also cover nested
paths and symlink escapes. This rule is an experiment, not a package
manager, source include or production module freeze.

Filesystem and dependency-edit witnesses accompany these literal cases: they
reject escape through symlinks, bound cycles/aggregate work, identify dependency
diagnostics/source maps, and invalidate stale edit revisions after a dependency
changes. A private body change can preserve the public contract fingerprint while
changing execution. The module loader cannot erase that change. The six
[tool contracts](edit-cases.json), frozen at `4f458f95` before tool support, are
replayed by [the module edit tests](../component/test_module_edits.py).

For full-flow qualification, submit every generated client to Core, then compare
Reference and native C at O0/O2 and with ASan/UBSan under both C compilers and both
call strategies. Public traps leave output sentinels untouched. A separately
admitted wrong private-helper/body mutation must fail the independent oracle.
No foreign grant is needed by these pure modules; this corpus does not qualify
resource finalizer imports, borrowed types, host views or cancellation.

`evidence.py` validates every retained observation against the literal corpus,
including exact native output preservation, dependency diagnostic origins and
the admitted body mutation. Corruption tests reject a missing sanitizer lane,
duplicated reference case, wrong result, hidden source change or lost refusal.

Existing single-file examples and APIs remain regression controls. Imported
public boundaries require explicit public domains and closed signatures; private
types cannot leak through those interfaces. Keep nominal identity independent of
range equality or aliases, and keep the root's legacy behavior explicit during
migration. Read the [experiment plan](../../authoring/modules/README.md).


Implementation qualification uses `replay.py` and the independent `observer.c`.
Independent unit groups also exercise alias-neutral API fingerprints, diamond reuse,
private name isolation, dependency snapshot changes, file-aware maps and in-root
nested imports. Development loading is bounded to 32 files, depth 16 and 256 KiB
aggregate source, retaining the individual 64 KiB lexical limit. Filesystem
escape and graph over-budget refusals are checked independently of code emission.
Existing single-file behavior remains a separate regression control.

A later holdout found that preloading a leaf could hide a depth-17 path from
the recursive reader. Admission now checks the complete DAG depth independently
of import order; depth 16 remains accepted. Snapshot rereads are bounded even
when an outside writer grows a source file.

The [current replay](../../../docs/spec/results/surface-modules-current.json)
repeats all 36 cases after the depth fix with Surface and rebuilt Core tools at
`9a2dd5ea`. The [edit replay](../../../docs/spec/results/surface-module-edits.json)
uses six separately frozen output cases and the actual editor CLI. Clang/GCC
each pass 12 reference /36 native observations across both strategies, then
observe a dependency-body change and refuse the stale root edit. Source freshness
is independent of the unchanged public API.

## Source file availability

The separate [nine-case IO packet](io-cases.json), frozen at `3791ed6bd`, covers
regular files, in-root symlinks, FIFO replacements before loading and during final
freshness, equal-byte import retargets, directories and the existing size ceiling.
The original reader blocks in all four FIFO cases; owned parent timeouts expose
those failures rather than counting them as compiler refusals.

The reader now opens without waiting for a local FIFO writer and checks the
opened descriptor is a regular file. Initial invalid file kinds produce normal
`S_IMPORT`; final invalid replacements make `unchanged()` false. UTF-8, the
65,536-byte file limit, graph budgets, canonical paths and nominal identities
retain their meanings. `test_module_io.py` isolates each case in an owned child;
its parent timeout remains a test failure.

This is practical handling of the offered local filesystem cases, not a hard
deadline for arbitrary regular filesystems or name resolution. Final rereads are
not atomic hostile-filesystem snapshots. Core grammar, callable declarations,
ABI and resource contracts are unaffected. The already qualified captured
`80f26bfb8`/`eff28c083` tool still executes its old reader: a later installation
must explicitly approve the new compiler object rather than silently repin it.

```sh
.venv/bin/python surface/tests/modules/replay.py --lake /path/to/pinned/lake \
  --cc clang --core-tools-built-from REV --artifacts /tmp/vive-modules \
  --report /tmp/vive-modules.json
# Add --edited with a fresh artifact directory for the root edit/retry replay.
```
