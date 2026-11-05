# Named multi-entry backend control

This protocol was frozen before implementation. Current qualification and public
`--bundle` usage are in the [tool guide](README.md#bundle-qualification); the
checks and oracles below remain the original control.

The public group tool already reduces Source process setup. Backend admission,
C generation and linking remain repeated. Before extending the tool, qualify a
strong control using **existing** `emit-core-export --export-name` and ordinary
Core imports. Preserve every default export and the earlier measurements.

Use the unchanged independent plain/module cases and changed-root/private-body
cases. For inline/shared, emit each selected entry separately with a distinct
Core name `bundle_entry_0`, `bundle_entry_1`, and so on. Each source file has one
public named root; named shared helpers retain S-EXPORT-001 privacy. Write an
ordinary importing Core module over those products. Check that complete module
through public Core admission and execute every selected root against the same
frozen literal oracles. No Surface producer/bundle flag is implemented yet.

Compare Core's separate `nativeC export` calls with its existing `export-many`
over that module, choosing distinct C symbols. Keep all generated headers and
declarations. Check exact C/header equality when rendering is unaffected; if
composition changes it, retain the difference and qualify behavior explicitly
before any cost claim. Do not edit an oracle to accept a new output.

Build one shared library with all selected external C symbols, using matched
Clang options, and run the existing independent scalar/Bool/Result/trap observer
against each symbol. Cover O0/O2/fatal ASan/UBSan and preserve untouched outputs
on traps. Include the full module/source/header/API mapping and actual command
receipts. Named imports must not expose private helpers or tolerate duplicate
public entries. A wrong-result control must be admitted and caught independently.

Only after this control qualifies, compare backend batching with the strongest
existing workflow. Count aggregation source, every compiler/linker invocation,
metadata and complete installed library bytes. Combining several ELF files is
a packaging choice available to other languages too, not a novel code-generation
win. A smaller combined library does not establish a smaller complete application
or DefraDB parity. Any future optional Source bundle should preserve current
defaults, guards, source revisions and failure/publication contracts and receive
paired tooling review before admission. Core implementation and owner-held ports
remain untouched.

## Control checkpoint and candidate boundary

Receiver `07e963a5`, retained by `f0cfeb34`, passes all ten modules, eighteen
exact separate/bulk C products, 86 Reference / 258 native observations, eleven
visibility/duplicate refusals and the admitted wrong-entry holdout. The raw
[control](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/export-groups/named-bundle-control.json)
retains every command. The CLI still has no bundle option.

The next producer is internal `prepare(..., bundle=True)`. It names each root
`bundle_entry_N`, adds an ordinary `exports.vive` importing module, and returns
that relative `core_module` in the manifest/receipt. Default plans retain their
current products and manifest shape. Source freshness, exclusive output creation
and the final atomic completion marker cover the importing module too. This is
source generation, not Core admission or a native library build. Compare its
Core, maps, APIs and actual reference/native observations with the already
qualified control before public registration; preserve all original oracles.
